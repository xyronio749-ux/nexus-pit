import NexusPit.Orig2

/-!
NEXUS-PIT — NX-094 (3): makine katmanının temeli.

* `QP`: SADELEŞTİRİLMEMİŞ kesir, `(pay : ℤ, payda : ℕ)`, payda pozitif (`QP.Pos`).
  `qadd`, `qmul` ebob almaz. Ağırlık `QP.W = |pay| + payda`; `W (p+q), W (p·q) ≤ W p · W q`.
* `MCost`: her temel işlemin bedeli (kesir toplama/çarpma/sıfır sınaması, sayı → kesir,
  katsayı okuma, liste dizini okuma, doğal sayı toplama/çarpma, karşılaştırma, hücre yazma,
  denetim adımı). İki örnek: `arithMC` (yalnız kesir işlemleri 1) ve `stdMC` (log-maliyetli,
  bit uzunluklarıyla).
* `evalM`: özgün formülü açık liste noktasında kesirlerle değerlendirir, bedeliyle;
  `val_evalM`: değeri `evalL`; `W_evalM`: `W ≤ Wt H·(M+1)^ℓ`; `evalM_cost_le`.
-/

namespace NexusPit

namespace Formula

section QPair

/-- Sadeleştirilmemiş kesir. -/
structure QP where
  /-- Pay. -/
  num : ℤ
  /-- Payda (pozitif tutulur). -/
  den : ℕ

/-- Payda pozitif. -/
def QP.Pos (p : QP) : Prop := 0 < p.den

/-- Kesrin değeri. -/
def QP.val (p : QP) : ℚ := (p.num : ℚ) / (p.den : ℚ)

/-- Ağırlık `|a| + b`. -/
def QP.W (p : QP) : ℕ := p.num.natAbs + p.den

/-- Toplama (ebob yok). -/
def qadd (p q : QP) : QP := ⟨p.num * q.den + q.num * p.den, p.den * q.den⟩

/-- Çarpma (ebob yok). -/
def qmul (p q : QP) : QP := ⟨p.num * q.num, p.den * q.den⟩

/-- Doğal sayı. -/
def qnat (n : ℕ) : QP := ⟨n, 1⟩

/-- Girdi katsayısı. -/
def qrat (q : ℚ) : QP := ⟨q.num, q.den⟩

theorem pos_qadd {p q : QP} (hp : p.Pos) (hq : q.Pos) : (qadd p q).Pos := Nat.mul_pos hp hq
theorem pos_qmul {p q : QP} (hp : p.Pos) (hq : q.Pos) : (qmul p q).Pos := Nat.mul_pos hp hq
theorem pos_qnat (n : ℕ) : (qnat n).Pos := Nat.one_pos
theorem pos_qrat (q : ℚ) : (qrat q).Pos := q.den_pos

theorem val_qadd {p q : QP} (hp : p.Pos) (hq : q.Pos) : (qadd p q).val = p.val + q.val := by
  have h1 : (p.den : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : (q.den : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [QP.val, qadd]
  push_cast
  field_simp

theorem val_qmul {p q : QP} (hp : p.Pos) (hq : q.Pos) : (qmul p q).val = p.val * q.val := by
  have h1 : (p.den : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : (q.den : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [QP.val, qmul]
  push_cast
  field_simp

theorem val_qnat (n : ℕ) : (qnat n).val = n := by simp [QP.val, qnat]

theorem val_qrat (q : ℚ) : (qrat q).val = q := by
  simp only [QP.val, qrat]
  exact Rat.num_div_den q

theorem val_eq_zero_iff {p : QP} (hp : p.Pos) : p.val = 0 ↔ p.num = 0 := by
  have h1 : (p.den : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [QP.val, div_eq_zero_iff, Int.cast_eq_zero, h1, or_false]

theorem W_qadd (p q : QP) : (qadd p q).W ≤ p.W * q.W := by
  simp only [QP.W, qadd]
  have h := Int.natAbs_add_le (p.num * q.den) (q.num * p.den)
  rw [Int.natAbs_mul, Int.natAbs_mul] at h
  simp only [Int.natAbs_natCast] at h
  have e : (p.num.natAbs + p.den) * (q.num.natAbs + q.den) =
      p.num.natAbs * q.num.natAbs + p.num.natAbs * q.den + q.num.natAbs * p.den +
        p.den * q.den := by
    ring
  omega

theorem W_qmul (p q : QP) : (qmul p q).W ≤ p.W * q.W := by
  simp only [QP.W, qmul, Int.natAbs_mul]
  have e : (p.num.natAbs + p.den) * (q.num.natAbs + q.den) =
      p.num.natAbs * q.num.natAbs + p.den * q.den +
        (p.num.natAbs * q.den + p.den * q.num.natAbs) := by
    ring
  omega

theorem W_qnat (n : ℕ) : (qnat n).W = n + 1 := by simp [QP.W, qnat]

theorem W_qrat (q : ℚ) : (qrat q).W = wt q := rfl

theorem one_le_W {p : QP} (hp : p.Pos) : 1 ≤ p.W := by
  unfold QP.W QP.Pos at *
  omega

end QPair

section MCostDef

/-- **Makine maliyet modeli.** -/
structure MCost where
  /-- Kesir toplama. -/
  add : QP → QP → ℕ
  /-- Kesir çarpma. -/
  mul : QP → QP → ℕ
  /-- Pay sıfır mı. -/
  zero : QP → ℕ
  /-- Doğal sayıyı kesre çevirme. -/
  ofNat : ℕ → ℕ
  /-- Girdi katsayısını okuma. -/
  ofRat : ℚ → ℕ
  /-- Listenin `i`. hücresini (değeri `v`) okuma: dolaşma + okuma. -/
  read : ℕ → ℕ → ℕ
  /-- Doğal sayı toplama. -/
  nadd : ℕ → ℕ → ℕ
  /-- Doğal sayı çarpma. -/
  nmul : ℕ → ℕ → ℕ
  /-- Doğal sayı karşılaştırma. -/
  cmp : ℕ → ℕ → ℕ
  /-- Listeye değeri `v` olan hücre yazma. -/
  cons : ℕ → ℕ
  /-- Özgün değişken etiketini kopyalama. -/
  lab : ℕ → ℕ
  /-- Denetim adımı (düğüm ziyareti, döngü yinelemesi, işaretçi kopyası). -/
  step : ℕ

/-- Yalnız kesir aritmetiğini sayan model. -/
def arithMC : MCost :=
  ⟨fun _ _ => 1, fun _ _ => 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0,
    fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩

/-- Tam sayı bit uzunluğu. -/
def zsize (z : ℤ) : ℕ := Nat.size z.natAbs

/-- Okul çarpması bedeli. -/
def cZmul (x y : ℤ) : ℕ := (zsize x + 1) * (zsize y + 1)

/-- Toplama bedeli. -/
def cZadd (x y : ℤ) : ℕ := zsize x + zsize y + 1

/-- **Standart (log-maliyetli) model.** Tam sayı işlemleri bit uzunluklarıyla (çarpma okul
yöntemi), liste okuma `i + 1` hücre dolaşma + sayı uzunluğu, karşılaştırma iki sayının
uzunlukları, her denetim adımı 1. -/
def stdMC : MCost where
  add p q := cZmul p.num q.den + cZmul q.num p.den + cZadd (p.num * q.den) (q.num * p.den) +
    cZmul p.den q.den + 1
  mul p q := cZmul p.num q.num + cZmul p.den q.den + 1
  zero p := zsize p.num + 1
  ofNat n := Nat.size n + 2
  ofRat q := Nat.size q.num.natAbs + Nat.size q.den + 2
  read i v := i + 1 + Nat.size v + 1
  nadd a b := Nat.size a + Nat.size b + 1
  nmul a b := (Nat.size a + 1) * (Nat.size b + 1)
  cmp a b := Nat.size a + Nat.size b + 1
  cons v := Nat.size v + 1
  lab v := Nat.size v + 1
  step := 1

/-- **Model sınırı.** Ağırlığı `≤ B` kesirler, `≤ M` doğal sayılar, `≤ Lab` etiketler, `< n`
dizinler için her işlem `≤ c`. -/
structure MCost.Bnd (mc : MCost) (B M Lab n c : ℕ) : Prop where
  add : ∀ p q : QP, p.W ≤ B → q.W ≤ B → mc.add p q ≤ c
  mul : ∀ p q : QP, p.W ≤ B → q.W ≤ B → mc.mul p q ≤ c
  zero : ∀ p : QP, p.W ≤ B → mc.zero p ≤ c
  ofNat : ∀ a ≤ M, mc.ofNat a ≤ c
  ofRat : ∀ q : ℚ, wt q ≤ B → mc.ofRat q ≤ c
  read : ∀ i < n, ∀ v ≤ M, mc.read i v ≤ c
  nadd : ∀ a b, a ≤ M → b ≤ M → mc.nadd a b ≤ c
  nmul : ∀ a b, a ≤ M → b ≤ M → mc.nmul a b ≤ c
  cmp : ∀ a b, a ≤ Lab → b ≤ Lab → mc.cmp a b ≤ c
  cons : ∀ a ≤ M, mc.cons a ≤ c
  lab : ∀ a ≤ Lab, mc.lab a ≤ c
  step : mc.step ≤ c

theorem arithMC_bnd (B M Lab n : ℕ) : arithMC.Bnd B M Lab n 1 :=
  ⟨fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => Nat.zero_le _,
    fun _ _ => Nat.zero_le _, fun _ _ _ _ => Nat.zero_le _, fun _ _ _ _ => Nat.zero_le _,
    fun _ _ _ _ => Nat.zero_le _, fun _ _ _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
    fun _ _ => Nat.zero_le _, Nat.zero_le _⟩

end MCostDef

section EvalM

/-- **Makine değerlendirmesi.** Özgün formül, liste noktası, sadeleştirilmemiş kesirler. -/
def evalM (mc : MCost) (xs : List ℕ) : Formula ℚ → QP × ℕ
  | leaf i a b =>
      let x := xs.getD i 0
      let p := qmul (qrat a) (qnat x)
      (qadd p (qrat b), mc.step + mc.read i x + mc.ofNat x + mc.ofRat a + mc.mul (qrat a) (qnat x)
        + mc.ofRat b + mc.add p (qrat b))
  | const c => (qrat c, mc.step + mc.ofRat c)
  | add α β L R =>
      let l := evalM mc xs L
      let r := evalM mc xs R
      let s := qadd l.fst r.fst
      let m := qmul (qrat α) s
      (qadd m (qrat β), l.snd + r.snd + mc.step + mc.add l.fst r.fst + mc.ofRat α +
        mc.mul (qrat α) s + mc.ofRat β + mc.add m (qrat β))
  | mul α β L R =>
      let l := evalM mc xs L
      let r := evalM mc xs R
      let s := qmul l.fst r.fst
      let m := qmul (qrat α) s
      (qadd m (qrat β), l.snd + r.snd + mc.step + mc.mul l.fst r.fst + mc.ofRat α +
        mc.mul (qrat α) s + mc.ofRat β + mc.add m (qrat β))

theorem evalM_fst_indep (mc mc' : MCost) (xs : List ℕ) : ∀ G : Formula ℚ,
    (evalM mc xs G).fst = (evalM mc' xs G).fst
  | leaf _ _ _ => rfl
  | const _ => rfl
  | add α β L R => by simp only [evalM, evalM_fst_indep mc mc' xs L, evalM_fst_indep mc mc' xs R]
  | mul α β L R => by simp only [evalM, evalM_fst_indep mc mc' xs L, evalM_fst_indep mc mc' xs R]

theorem pos_evalM (mc : MCost) (xs : List ℕ) : ∀ G : Formula ℚ, (evalM mc xs G).fst.Pos
  | leaf _ a b => pos_qadd (pos_qmul (pos_qrat a) (pos_qnat _)) (pos_qrat b)
  | const c => pos_qrat c
  | add α β L R => pos_qadd (pos_qmul (pos_qrat α)
      (pos_qadd (pos_evalM mc xs L) (pos_evalM mc xs R))) (pos_qrat β)
  | mul α β L R => pos_qadd (pos_qmul (pos_qrat α)
      (pos_qmul (pos_evalM mc xs L) (pos_evalM mc xs R))) (pos_qrat β)

/-- **Değer doğru.** -/
theorem val_evalM (mc : MCost) (xs : List ℕ) : ∀ G : Formula ℚ,
    (evalM mc xs G).fst.val = evalL xs G
  | leaf i a b => by
      simp only [evalM]
      rw [val_qadd (pos_qmul (pos_qrat a) (pos_qnat _)) (pos_qrat b),
        val_qmul (pos_qrat a) (pos_qnat _), val_qrat, val_qnat, val_qrat]
      rfl
  | const c => by simp only [evalM]; rw [val_qrat]; rfl
  | add α β L R => by
      have hL := pos_evalM mc xs L
      have hR := pos_evalM mc xs R
      simp only [evalM]
      rw [val_qadd (pos_qmul (pos_qrat α) (pos_qadd hL hR)) (pos_qrat β),
        val_qmul (pos_qrat α) (pos_qadd hL hR), val_qadd hL hR, val_qrat, val_qrat,
        val_evalM mc xs L, val_evalM mc xs R]
      rfl
  | mul α β L R => by
      have hL := pos_evalM mc xs L
      have hR := pos_evalM mc xs R
      simp only [evalM]
      rw [val_qadd (pos_qmul (pos_qrat α) (pos_qmul hL hR)) (pos_qrat β),
        val_qmul (pos_qrat α) (pos_qmul hL hR), val_qmul hL hR, val_qrat, val_qrat,
        val_evalM mc xs L, val_evalM mc xs R]
      rfl

theorem le_pt_bound {xs : List ℕ} {M : ℕ} (hx : ∀ a ∈ xs, a ≤ M) (i : ℕ) : xs.getD i 0 ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  cases h : xs[i]? with
  | none => simp
  | some v => simpa using hx v (List.mem_of_getElem? h)

/-- **Ağırlık sınırı.** -/
theorem W_evalM (mc : MCost) (xs : List ℕ) (M : ℕ) (hx : ∀ a ∈ xs, a ≤ M) : ∀ G : Formula ℚ,
    (evalM mc xs G).fst.W ≤ Wt G * (M + 1) ^ nLeaves G
  | leaf i a b => by
      simp only [evalM]
      change _ ≤ wt a * wt b * (M + 1) ^ 1
      have h1 := W_qadd (qmul (qrat a) (qnat (xs.getD i 0))) (qrat b)
      have h2 := W_qmul (qrat a) (qnat (xs.getD i 0))
      rw [W_qnat, W_qrat] at h2
      rw [W_qrat] at h1
      have h3 : wt a * (xs.getD i 0 + 1) ≤ wt a * (M + 1) :=
        Nat.mul_le_mul_left _ (by have := le_pt_bound hx i; omega)
      calc _ ≤ _ := h1
        _ ≤ wt a * (M + 1) * wt b := Nat.mul_le_mul_right _ (le_trans h2 h3)
        _ = wt a * wt b * (M + 1) ^ 1 := by ring
  | const c => by
      simp only [evalM]
      change wt c ≤ wt c * (M + 1) ^ 0
      simp
  | add α β L R => by
      have hL := W_evalM mc xs M hx L
      have hR := W_evalM mc xs M hx R
      simp only [evalM]
      change _ ≤ wt α * wt β * Wt L * Wt R * (M + 1) ^ nLeaves (add α β L R)
      rw [nLeaves_add, pow_add]
      calc _ ≤ wt α * ((evalM mc xs L).fst.W * (evalM mc xs R).fst.W) * wt β := by
            refine le_trans (W_qadd _ _) ?_
            rw [W_qrat]
            exact Nat.mul_le_mul_right _ (le_trans (W_qmul _ _)
              (by rw [W_qrat]; exact Nat.mul_le_mul_left _ (W_qadd _ _)))
        _ ≤ wt α * ((Wt L * (M + 1) ^ nLeaves L) * (Wt R * (M + 1) ^ nLeaves R)) * wt β :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hL hR))
        _ = _ := by ring
  | mul α β L R => by
      have hL := W_evalM mc xs M hx L
      have hR := W_evalM mc xs M hx R
      simp only [evalM]
      change _ ≤ wt α * wt β * Wt L * Wt R * (M + 1) ^ nLeaves (mul α β L R)
      rw [nLeaves_mul, pow_add]
      calc _ ≤ wt α * ((evalM mc xs L).fst.W * (evalM mc xs R).fst.W) * wt β := by
            refine le_trans (W_qadd _ _) ?_
            rw [W_qrat]
            exact Nat.mul_le_mul_right _ (le_trans (W_qmul _ _)
              (by rw [W_qrat]; exact Nat.mul_le_mul_left _ (W_qmul _ _)))
        _ ≤ wt α * ((Wt L * (M + 1) ^ nLeaves L) * (Wt R * (M + 1) ^ nLeaves R)) * wt β :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hL hR))
        _ = _ := by ring

/-- Düğüm başına bedel çarpanı (en çok 7 temel işlem). -/
theorem evalM_cost_le (mc : MCost) (B M Lab n c : ℕ) (hmc : mc.Bnd B M Lab n c)
    (xs : List ℕ) (hx : ∀ a ∈ xs, a ≤ M) :
    ∀ G : Formula ℚ, (∀ j ∈ G.leafVars, j < n) → Wt G * (M + 1) ^ nLeaves G ≤ B →
      (evalM mc xs G).snd ≤ 7 * fsize G * c
  | leaf i a b, hV, hB => by
      have hi : i < n := hV i (by simp [mem_leafVars', leafList])
      have ha := one_le_wt a
      have hb := one_le_wt b
      change wt a * wt b * (M + 1) ^ 1 ≤ B at hB
      rw [pow_one] at hB
      have hxM := le_pt_bound hx i
      have hxB : (qnat (xs.getD i 0)).W ≤ B := by
        rw [W_qnat]
        calc _ ≤ M + 1 := by omega
          _ ≤ wt a * wt b * (M + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
          _ ≤ B := hB
      have hwa : wt a ≤ B := le_trans (le_trans (Nat.le_mul_of_pos_right _ hb)
        (Nat.le_mul_of_pos_right _ (by omega))) hB
      have hwb : wt b ≤ B := le_trans (le_trans (Nat.le_mul_of_pos_left _ ha)
        (Nat.le_mul_of_pos_right _ (by omega))) hB
      have hax : (qmul (qrat a) (qnat (xs.getD i 0))).W ≤ B := by
        refine le_trans (W_qmul _ _) (le_trans ?_ hB)
        rw [W_qrat, W_qnat]
        calc wt a * (xs.getD i 0 + 1) ≤ wt a * (M + 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ wt a * wt b * (M + 1) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hb)
      have o1 := hmc.step
      have o2 := hmc.read i hi _ hxM
      have o3 := hmc.ofNat _ hxM
      have o4 := hmc.ofRat a hwa
      have o5 := hmc.mul _ _ (by rw [W_qrat]; exact hwa) hxB
      have o6 := hmc.ofRat b hwb
      have o7 := hmc.add _ _ hax (by rw [W_qrat]; exact hwb)
      simp only [evalM, fsize]
      omega
  | const c', _, hB => by
      change wt c' * (M + 1) ^ 0 ≤ B at hB
      simp only [pow_zero, mul_one] at hB
      have o1 := hmc.step
      have o2 := hmc.ofRat c' hB
      simp only [evalM, fsize]
      omega
  | add α β L R, hV, hB => by
      have hVL : ∀ j ∈ L.leafVars, j < n := fun j hj => hV j (mem_leafVars_add.mpr (Or.inl hj))
      have hVR : ∀ j ∈ R.leafVars, j < n := fun j hj => hV j (mem_leafVars_add.mpr (Or.inr hj))
      have hα := one_le_wt α
      have hβ := one_le_wt β
      have hM1 : 1 ≤ (M + 1) ^ nLeaves L := Nat.one_le_pow _ _ (by omega)
      have hM2 : 1 ≤ (M + 1) ^ nLeaves R := Nat.one_le_pow _ _ (by omega)
      set XL := Wt L * (M + 1) ^ nLeaves L with hXL
      set XR := Wt R * (M + 1) ^ nLeaves R with hXR
      have hBe : wt α * wt β * (XL * XR) ≤ B := by
        refine le_trans (le_of_eq ?_) hB
        change wt α * wt β * (XL * XR) = wt α * wt β * Wt L * Wt R *
          (M + 1) ^ nLeaves (add α β L R)
        rw [nLeaves_add, pow_add, hXL, hXR]
        ring
      have hXL1 : 1 ≤ XL := Nat.mul_pos (one_le_Wt L) hM1
      have hXR1 : 1 ≤ XR := Nat.mul_pos (one_le_Wt R) hM2
      have hab : 1 ≤ wt α * wt β := Nat.mul_pos hα hβ
      have hLB : XL ≤ B := le_trans (le_trans (Nat.le_mul_of_pos_right _ hXR1)
        (Nat.le_mul_of_pos_left _ hab)) hBe
      have hRB : XR ≤ B := le_trans (le_trans (Nat.le_mul_of_pos_left _ hXL1)
        (Nat.le_mul_of_pos_left _ hab)) hBe
      have hLRB : XL * XR ≤ B := le_trans (Nat.le_mul_of_pos_left _ hab) hBe
      have hαB : wt α ≤ B := le_trans (le_trans (Nat.le_mul_of_pos_right _ hβ)
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos hXL1 hXR1))) hBe
      have hβB : wt β ≤ B := le_trans (le_trans (Nat.le_mul_of_pos_left _ hα)
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos hXL1 hXR1))) hBe
      have eL := W_evalM mc xs M hx L
      have eR := W_evalM mc xs M hx R
      have hs : (qadd (evalM mc xs L).fst (evalM mc xs R).fst).W ≤ XL * XR :=
        le_trans (W_qadd _ _) (Nat.mul_le_mul eL eR)
      have hm : (qmul (qrat α) (qadd (evalM mc xs L).fst (evalM mc xs R).fst)).W ≤ B := by
        calc _ ≤ wt α * (XL * XR) := le_trans (W_qmul _ _) (Nat.mul_le_mul_left _ hs)
          _ ≤ wt α * wt β * (XL * XR) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hβ)
          _ ≤ B := hBe
      have cL := evalM_cost_le mc B M Lab n c hmc xs hx L hVL hLB
      have cR := evalM_cost_le mc B M Lab n c hmc xs hx R hVR hRB
      have o1 := hmc.step
      have o2 := hmc.add _ _ (le_trans eL hLB) (le_trans eR hRB)
      have o3 := hmc.ofRat α hαB
      have o4 := hmc.mul _ _ (by rw [W_qrat]; exact hαB) (le_trans hs hLRB)
      have o5 := hmc.ofRat β hβB
      have o6 := hmc.add _ _ hm (by rw [W_qrat]; exact hβB)
      simp only [evalM, fsize]
      nlinarith
  | mul α β L R, hV, hB => by
      have hVL : ∀ j ∈ L.leafVars, j < n := fun j hj => hV j (mem_leafVars_mul.mpr (Or.inl hj))
      have hVR : ∀ j ∈ R.leafVars, j < n := fun j hj => hV j (mem_leafVars_mul.mpr (Or.inr hj))
      have hα := one_le_wt α
      have hβ := one_le_wt β
      have hM1 : 1 ≤ (M + 1) ^ nLeaves L := Nat.one_le_pow _ _ (by omega)
      have hM2 : 1 ≤ (M + 1) ^ nLeaves R := Nat.one_le_pow _ _ (by omega)
      set XL := Wt L * (M + 1) ^ nLeaves L with hXL
      set XR := Wt R * (M + 1) ^ nLeaves R with hXR
      have hBe : wt α * wt β * (XL * XR) ≤ B := by
        refine le_trans (le_of_eq ?_) hB
        change wt α * wt β * (XL * XR) = wt α * wt β * Wt L * Wt R *
          (M + 1) ^ nLeaves (mul α β L R)
        rw [nLeaves_mul, pow_add, hXL, hXR]
        ring
      have hXL1 : 1 ≤ XL := Nat.mul_pos (one_le_Wt L) hM1
      have hXR1 : 1 ≤ XR := Nat.mul_pos (one_le_Wt R) hM2
      have hab : 1 ≤ wt α * wt β := Nat.mul_pos hα hβ
      have hLB : XL ≤ B := le_trans (le_trans (Nat.le_mul_of_pos_right _ hXR1)
        (Nat.le_mul_of_pos_left _ hab)) hBe
      have hRB : XR ≤ B := le_trans (le_trans (Nat.le_mul_of_pos_left _ hXL1)
        (Nat.le_mul_of_pos_left _ hab)) hBe
      have hLRB : XL * XR ≤ B := le_trans (Nat.le_mul_of_pos_left _ hab) hBe
      have hαB : wt α ≤ B := le_trans (le_trans (Nat.le_mul_of_pos_right _ hβ)
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos hXL1 hXR1))) hBe
      have hβB : wt β ≤ B := le_trans (le_trans (Nat.le_mul_of_pos_left _ hα)
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos hXL1 hXR1))) hBe
      have eL := W_evalM mc xs M hx L
      have eR := W_evalM mc xs M hx R
      have hs : (qmul (evalM mc xs L).fst (evalM mc xs R).fst).W ≤ XL * XR :=
        le_trans (W_qmul _ _) (Nat.mul_le_mul eL eR)
      have hm : (qmul (qrat α) (qmul (evalM mc xs L).fst (evalM mc xs R).fst)).W ≤ B := by
        calc _ ≤ wt α * (XL * XR) := le_trans (W_qmul _ _) (Nat.mul_le_mul_left _ hs)
          _ ≤ wt α * wt β * (XL * XR) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hβ)
          _ ≤ B := hBe
      have cL := evalM_cost_le mc B M Lab n c hmc xs hx L hVL hLB
      have cR := evalM_cost_le mc B M Lab n c hmc xs hx R hVR hRB
      have o1 := hmc.step
      have o2 := hmc.mul _ _ (le_trans eL hLB) (le_trans eR hRB)
      have o3 := hmc.ofRat α hαB
      have o4 := hmc.mul _ _ (by rw [W_qrat]; exact hαB) (le_trans hs hLRB)
      have o5 := hmc.ofRat β hβB
      have o6 := hmc.add _ _ hm (by rw [W_qrat]; exact hβB)
      simp only [evalM, fsize]
      nlinarith

/-- Sayaçlı sıfır sınaması. -/
def testM (mc : MCost) (xs : List ℕ) (H : Formula ℚ) : Bool × ℕ :=
  (decide ((evalM mc xs H).fst.num ≠ 0), (evalM mc xs H).snd + mc.zero (evalM mc xs H).fst)

theorem testM_fst (mc : MCost) (xs : List ℕ) (H : Formula ℚ) :
    (testM mc xs H).fst = decide (evalL xs H ≠ 0) := by
  simp only [testM, ← val_evalM mc xs H, ne_eq, val_eq_zero_iff (pos_evalM mc xs H)]

theorem testM_cost_le (mc : MCost) (B M Lab n c : ℕ) (hmc : mc.Bnd B M Lab n c)
    (xs : List ℕ) (hx : ∀ a ∈ xs, a ≤ M) (H : Formula ℚ) (hV : ∀ j ∈ H.leafVars, j < n)
    (hB : Wt H * (M + 1) ^ nLeaves H ≤ B) : (testM mc xs H).snd ≤ 8 * fsize H * c := by
  have h1 := evalM_cost_le mc B M Lab n c hmc xs hx H hV hB
  have h2 := hmc.zero _ (le_trans (W_evalM mc xs M hx H) hB)
  have h3 : c ≤ fsize H * c := Nat.le_mul_of_pos_left _ (one_le_fsize H)
  simp only [testM]
  nlinarith

end EvalM

section PointOps

/-- Sayaçlı `h + σ`. -/
def addPM (mc : MCost) : List ℕ → List ℕ → List ℕ × ℕ
  | a :: h, c :: σ => ((a + c) :: (addPM mc h σ).fst,
      mc.nadd a c + mc.cons (a + c) + mc.step + (addPM mc h σ).snd)
  | _, _ => ([], mc.step)

/-- Sayaçlı `σ + t·h`. -/
def linePM (mc : MCost) (t : ℕ) : List ℕ → List ℕ → List ℕ × ℕ
  | a :: σ, c :: h => ((a + t * c) :: (linePM mc t σ h).fst,
      mc.nmul t c + mc.nadd a (t * c) + mc.cons (a + t * c) + mc.step + (linePM mc t σ h).snd)
  | _, _ => ([], mc.step)

theorem addPM_fst (mc : MCost) : ∀ h σ : List ℕ, (addPM mc h σ).fst = addP h σ
  | [], _ => by cases ‹List ℕ› <;> rfl
  | _ :: _, [] => rfl
  | a :: h, c :: σ => by simp [addPM, addP, addPM_fst mc h σ]

theorem linePM_fst (mc : MCost) (t : ℕ) : ∀ σ h : List ℕ, (linePM mc t σ h).fst = lineP σ h t
  | [], _ => by cases ‹List ℕ› <;> rfl
  | _ :: _, [] => rfl
  | a :: σ, c :: h => by simp [linePM, lineP, linePM_fst mc t σ h]

theorem addPM_cost_le (mc : MCost) (B M Lab n c : ℕ) (hmc : mc.Bnd B M Lab n c) :
    ∀ h σ : List ℕ, (∀ j, pt h j + pt σ j ≤ M) → (addPM mc h σ).snd ≤ (3 * h.length + 1) * c
  | [], σ, _ => by cases σ <;> simp [addPM, hmc.step]
  | _ :: _, [], _ => by simp [addPM]; nlinarith [hmc.step]
  | a :: h, d :: σ, hM => by
      have h0 := hM 0
      simp only [pt, List.getD_cons_zero] at h0
      have ih := addPM_cost_le mc B M Lab n c hmc h σ (fun j => by
        have := hM (j + 1)
        simpa [pt] using this)
      have o1 := hmc.nadd a d (by omega) (by omega)
      have o2 := hmc.cons (a + d) h0
      have o3 := hmc.step
      simp only [addPM, List.length_cons]
      nlinarith

theorem linePM_cost_le (mc : MCost) (B M Lab n c : ℕ) (hmc : mc.Bnd B M Lab n c) (t : ℕ)
    (htM : t ≤ M) : ∀ σ h : List ℕ, (∀ j, pt σ j + t * pt h j ≤ M) → (∀ j, pt h j ≤ M) →
      (linePM mc t σ h).snd ≤ (4 * σ.length + 1) * c
  | [], h, _, _ => by cases h <;> simp [linePM, hmc.step]
  | _ :: _, [], _, _ => by simp [linePM]; nlinarith [hmc.step]
  | a :: σ, d :: h, hM, hh => by
      have h0 := hM 0
      have hd := hh 0
      simp only [pt, List.getD_cons_zero] at h0 hd
      have ih := linePM_cost_le mc B M Lab n c hmc t htM σ h
        (fun j => by have := hM (j + 1); simpa [pt] using this)
        (fun j => by have := hh (j + 1); simpa [pt] using this)
      have o1 := hmc.nmul t d htM hd
      have o2 := hmc.nadd a (t * d) (by omega) (by omega)
      have o3 := hmc.cons (a + t * d) h0
      have o4 := hmc.step
      simp only [linePM, List.length_cons]
      nlinarith

end PointOps

end Formula

end NexusPit
