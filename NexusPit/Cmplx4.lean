import NexusPit.Cmplx3
import Mathlib.Data.Nat.Size

/-!
NEXUS-PIT — madde 13 (4): rasyonel girdiler için bit karmaşıklığı (D).

* `wt q = |pay(q)| + payda(q) = (|q| + 1)·payda(q)`; `wt (a·b) ≤ wt a · wt b`,
  `wt (a+b) ≤ wt a · wt b`; `bits q ≤ 2·size (wt q)`.
* `Wt H`: katsayı ağırlıklarının çarpımı. `wt_evalAt_le`: koordinatları `≤ M` noktada
  `wt (H(x)) ≤ Wt H · (M+1)^(yaprak sayısı)`; ara değerler de aynı sınırda (`evalC_cost_le`).
* `Wt_proc`: işlenmiş (sıfır temizlenmiş, katlanmış) formülde `Wt ≤ Wt G ^ 3`.
* `bitCM`: rasyonel işlem bedeli `(bits a + bits b + 1)²` (okul çarpması + Öklid ebob'u,
  sabit 1'e normalize), sıfır sınaması `bits + 1`, `ℕ → ℚ` `size + 1`, doğal sayı işlemi
  `(size + 1)²`. Bu bir MODEL varsayımıdır (Lean'in GMP uygulamasının ölçümü değil).
* `pitRun_bit_le`: toplam bit bedeli `≤ unitPoly k s · (4·S + 1)²`,
  `S = 9·coefBits F + s·((s+1)³(k+1) + 1) + 5`.
-/

namespace NexusPit

namespace Formula

open MvPolynomial

section Weight

/-- Ağırlık: `|pay| + payda`. -/
def wt (q : ℚ) : ℕ := q.num.natAbs + q.den

/-- Bit uzunluğu: pay ve paydanın bit sayıları toplamı. -/
def bits (q : ℚ) : ℕ := Nat.size q.num.natAbs + Nat.size q.den

theorem wt_cast (q : ℚ) : (wt q : ℚ) = (|q| + 1) * q.den := by
  have h1 : (q.num.natAbs : ℚ) = |q| * q.den := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  simp only [wt, Nat.cast_add, h1]
  ring

theorem one_le_wt (q : ℚ) : 1 ≤ wt q := by
  have := q.den_pos
  unfold wt
  omega

theorem wt_mul (a b : ℚ) : wt (a * b) ≤ wt a * wt b := by
  have hd : (a * b).den ≤ a.den * b.den :=
    Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.mul_den_dvd a b)
  have hd' : ((a * b).den : ℚ) ≤ (a.den : ℚ) * b.den := by exact_mod_cast hd
  rw [← Nat.cast_le (α := ℚ), Nat.cast_mul, wt_cast, wt_cast, wt_cast, abs_mul]
  have h1 : 0 ≤ |a| := abs_nonneg a
  have h2 : 0 ≤ |b| := abs_nonneg b
  have key : |a| * |b| + 1 ≤ (|a| + 1) * (|b| + 1) := by nlinarith
  calc (|a| * |b| + 1) * ((a * b).den : ℚ) ≤ (|a| * |b| + 1) * ((a.den : ℚ) * b.den) :=
        mul_le_mul_of_nonneg_left hd' (by positivity)
    _ ≤ ((|a| + 1) * (|b| + 1)) * ((a.den : ℚ) * b.den) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = (|a| + 1) * a.den * ((|b| + 1) * b.den) := by ring

theorem wt_add (a b : ℚ) : wt (a + b) ≤ wt a * wt b := by
  have hd : (a + b).den ≤ a.den * b.den :=
    Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.add_den_dvd a b)
  have hd' : ((a + b).den : ℚ) ≤ (a.den : ℚ) * b.den := by exact_mod_cast hd
  rw [← Nat.cast_le (α := ℚ), Nat.cast_mul, wt_cast, wt_cast, wt_cast]
  have h1 : 0 ≤ |a| := abs_nonneg a
  have h2 : 0 ≤ |b| := abs_nonneg b
  have h3 := abs_add_le a b
  have key : |a + b| + 1 ≤ (|a| + 1) * (|b| + 1) := by nlinarith
  calc (|a + b| + 1) * ((a + b).den : ℚ) ≤ (|a + b| + 1) * ((a.den : ℚ) * b.den) :=
        mul_le_mul_of_nonneg_left hd' (by positivity)
    _ ≤ ((|a| + 1) * (|b| + 1)) * ((a.den : ℚ) * b.den) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = (|a| + 1) * a.den * ((|b| + 1) * b.den) := by ring

theorem wt_natCast (n : ℕ) : wt (n : ℚ) = n + 1 := by
  simp [wt]

theorem wt_zero : wt (0 : ℚ) = 1 := by
  simp [wt]

theorem size_le_size_of_le {m n : ℕ} (h : m ≤ n) : Nat.size m ≤ Nat.size n := Nat.size_le_size h

theorem size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem size_pow_le (a : ℕ) : ∀ e, Nat.size (a ^ e) ≤ e * Nat.size a + 1
  | 0 => by simp [Nat.size_one]
  | e + 1 => by
      rw [pow_succ]
      have := size_mul_le (a ^ e) a
      have := size_pow_le a e
      rw [Nat.succ_mul]
      omega

theorem size_le_self (m : ℕ) : Nat.size m ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self

theorem bits_le (q : ℚ) : bits q ≤ 2 * Nat.size (wt q) := by
  have h1 : Nat.size q.num.natAbs ≤ Nat.size (wt q) := Nat.size_le_size (by unfold wt; omega)
  have h2 : Nat.size q.den ≤ Nat.size (wt q) := Nat.size_le_size (by unfold wt; omega)
  unfold bits
  omega

theorem size_wt_le (q : ℚ) : Nat.size (wt q) ≤ bits q + 1 := by
  rw [Nat.size_le]
  have h1 := Nat.lt_size_self q.num.natAbs
  have h2 := Nat.lt_size_self q.den
  have h3 : 2 ^ Nat.size q.num.natAbs ≤ 2 ^ (bits q) :=
    Nat.pow_le_pow_right (by norm_num) (by unfold bits; omega)
  have h4 : 2 ^ Nat.size q.den ≤ 2 ^ (bits q) :=
    Nat.pow_le_pow_right (by norm_num) (by unfold bits; omega)
  rw [pow_succ]
  unfold wt
  omega

end Weight

section FWeight

/-- Formül ağırlığı: katsayı ağırlıklarının çarpımı. -/
def Wt : Formula ℚ → ℕ
  | leaf _ a b => wt a * wt b
  | const c => wt c
  | add α β L R => wt α * wt β * Wt L * Wt R
  | mul α β L R => wt α * wt β * Wt L * Wt R

/-- Katsayıların bit uzunlukları (+1) toplamı. -/
def coefBits : Formula ℚ → ℕ
  | leaf _ a b => bits a + bits b + 2
  | const c => bits c + 1
  | add α β L R => bits α + bits β + 2 + coefBits L + coefBits R
  | mul α β L R => bits α + bits β + 2 + coefBits L + coefBits R

theorem one_le_Wt : ∀ G : Formula ℚ, 1 ≤ Wt G
  | leaf _ a b => Nat.mul_pos (one_le_wt a) (one_le_wt b)
  | const c => one_le_wt c
  | add α β L R => Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (one_le_wt α) (one_le_wt β))
      (one_le_Wt L)) (one_le_Wt R)
  | mul α β L R => Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (one_le_wt α) (one_le_wt β))
      (one_le_Wt L)) (one_le_Wt R)

theorem size_Wt_le : ∀ G : Formula ℚ, Nat.size (Wt G) ≤ coefBits G
  | leaf _ a b => by
      have := size_mul_le (wt a) (wt b)
      have := size_wt_le a
      have := size_wt_le b
      simp only [Wt, coefBits]
      omega
  | const c => by
      have := size_wt_le c
      simp only [Wt, coefBits]
      omega
  | add α β L R => by
      have h1 := size_mul_le (wt α * wt β * Wt L) (Wt R)
      have h2 := size_mul_le (wt α * wt β) (Wt L)
      have h3 := size_mul_le (wt α) (wt β)
      have := size_wt_le α
      have := size_wt_le β
      have := size_Wt_le L
      have := size_Wt_le R
      simp only [Wt, coefBits]
      omega
  | mul α β L R => by
      have h1 := size_mul_le (wt α * wt β * Wt L) (Wt R)
      have h2 := size_mul_le (wt α * wt β) (Wt L)
      have h3 := size_mul_le (wt α) (wt β)
      have := size_wt_le α
      have := size_wt_le β
      have := size_Wt_le L
      have := size_Wt_le R
      simp only [Wt, coefBits]
      omega

theorem le_mul_of_one_le {a b : ℕ} (hb : 1 ≤ b) : a ≤ a * b := Nat.le_mul_of_pos_right a hb

theorem Wt_le_of_mem_subs : ∀ {G H : Formula ℚ}, H ∈ G.subs → Wt H ≤ Wt G ∧ nLeaves H ≤ nLeaves G
  | leaf _ _ _, H, h => by
      simp only [subs, List.mem_singleton] at h
      subst h
      exact ⟨le_rfl, le_rfl⟩
  | const _, H, h => by
      simp only [subs, List.mem_singleton] at h
      subst h
      exact ⟨le_rfl, le_rfl⟩
  | add α β L R, H, h => by
      simp only [subs, List.mem_cons, List.mem_append] at h
      have hα := one_le_wt α
      have hβ := one_le_wt β
      have hL := one_le_Wt L
      have hR := one_le_Wt R
      rcases h with rfl | h | h
      · exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨h1, h2⟩ := Wt_le_of_mem_subs h
        refine ⟨le_trans h1 ?_, by rw [nLeaves_add]; omega⟩
        simp only [Wt]
        calc Wt L ≤ wt α * wt β * Wt L := Nat.le_mul_of_pos_left _ (Nat.mul_pos hα hβ)
          _ ≤ wt α * wt β * Wt L * Wt R := le_mul_of_one_le hR
      · obtain ⟨h1, h2⟩ := Wt_le_of_mem_subs h
        refine ⟨le_trans h1 ?_, by rw [nLeaves_add]; omega⟩
        simp only [Wt]
        exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hα hβ) hL)
  | mul α β L R, H, h => by
      simp only [subs, List.mem_cons, List.mem_append] at h
      have hα := one_le_wt α
      have hβ := one_le_wt β
      have hL := one_le_Wt L
      have hR := one_le_Wt R
      rcases h with rfl | h | h
      · exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨h1, h2⟩ := Wt_le_of_mem_subs h
        refine ⟨le_trans h1 ?_, by rw [nLeaves_mul]; omega⟩
        simp only [Wt]
        calc Wt L ≤ wt α * wt β * Wt L := Nat.le_mul_of_pos_left _ (Nat.mul_pos hα hβ)
          _ ≤ wt α * wt β * Wt L * Wt R := le_mul_of_one_le hR
      · obtain ⟨h1, h2⟩ := Wt_le_of_mem_subs h
        refine ⟨le_trans h1 ?_, by rw [nLeaves_mul]; omega⟩
        simp only [Wt]
        exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hα hβ) hL)

/-- **Değer sınırı.** Koordinatları `≤ M` noktada `wt (H(x)) ≤ Wt H · (M+1)^ℓ`. -/
theorem wt_evalAt_le (x : ℕ → ℕ) (M : ℕ) (hx : ∀ j, x j ≤ M) : ∀ H : Formula ℚ,
    wt (evalAt x H) ≤ Wt H * (M + 1) ^ nLeaves H
  | leaf i a b => by
      change wt (a * (x i : ℚ) + b) ≤ wt a * wt b * (M + 1) ^ 1
      have h1 := wt_add (a * (x i : ℚ)) b
      have h2 := wt_mul a (x i : ℚ)
      rw [wt_natCast] at h2
      have h3 : wt a * (x i + 1) ≤ wt a * (M + 1) := Nat.mul_le_mul_left _ (by have := hx i; omega)
      calc wt (a * (x i : ℚ) + b) ≤ wt (a * (x i : ℚ)) * wt b := h1
        _ ≤ wt a * (M + 1) * wt b := Nat.mul_le_mul_right _ (le_trans h2 h3)
        _ = wt a * wt b * (M + 1) ^ 1 := by ring
  | const c => by
      change wt c ≤ wt c * (M + 1) ^ 0
      simp
  | add α β L R => by
      have hL := wt_evalAt_le x M hx L
      have hR := wt_evalAt_le x M hx R
      change wt (α * (evalAt x L + evalAt x R) + β) ≤
        wt α * wt β * Wt L * Wt R * (M + 1) ^ nLeaves (add α β L R)
      rw [nLeaves_add, pow_add]
      calc wt (α * (evalAt x L + evalAt x R) + β)
          ≤ wt α * (wt (evalAt x L) * wt (evalAt x R)) * wt β :=
            le_trans (wt_add _ _) (Nat.mul_le_mul_right _
              (le_trans (wt_mul _ _) (Nat.mul_le_mul_left _ (wt_add _ _))))
        _ ≤ wt α * ((Wt L * (M + 1) ^ nLeaves L) * (Wt R * (M + 1) ^ nLeaves R)) * wt β :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hL hR))
        _ = _ := by ring
  | mul α β L R => by
      have hL := wt_evalAt_le x M hx L
      have hR := wt_evalAt_le x M hx R
      change wt (α * (evalAt x L * evalAt x R) + β) ≤
        wt α * wt β * Wt L * Wt R * (M + 1) ^ nLeaves (mul α β L R)
      rw [nLeaves_mul, pow_add]
      calc wt (α * (evalAt x L * evalAt x R) + β)
          ≤ wt α * (wt (evalAt x L) * wt (evalAt x R)) * wt β :=
            le_trans (wt_add _ _) (Nat.mul_le_mul_right _
              (le_trans (wt_mul _ _) (Nat.mul_le_mul_left _ (wt_mul _ _))))
        _ ≤ wt α * ((Wt L * (M + 1) ^ nLeaves L) * (Wt R * (M + 1) ^ nLeaves R)) * wt β :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hL hR))
        _ = _ := by ring

/-- **Değerlendirme bedeli.** Bütün ara işlenenlerin ağırlığı `≤ Wt H · (M+1)^ℓ ≤ B`'dir;
işlem başı bedel `≤ c` ise toplam `≤ 3·fsize·c`. -/
theorem evalC_cost_le (cm : CostModel ℚ) (c B M : ℕ) (x : ℕ → ℕ) (hx : ∀ j, x j ≤ M)
    (hop : ∀ a b : ℚ, wt a ≤ B → wt b ≤ B → cm.add a b ≤ c ∧ cm.mul a b ≤ c)
    (hcast : ∀ j, cm.cast (x j) ≤ c) :
    ∀ H : Formula ℚ, Wt H * (M + 1) ^ nLeaves H ≤ B → (evalC cm x H).snd ≤ 3 * fsize H * c
  | leaf i a b, hB => by
      have hb := one_le_wt b
      have ha := one_le_wt a
      change wt a * wt b * (M + 1) ^ 1 ≤ B at hB
      rw [pow_one] at hB
      have hxi : wt (x i : ℚ) ≤ B := by
        rw [wt_natCast]
        have := hx i
        calc x i + 1 ≤ M + 1 := by omega
          _ ≤ wt a * wt b * (M + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
          _ ≤ B := hB
      have hwa : wt a ≤ B := le_trans (le_trans (Nat.le_mul_of_pos_right _ hb)
        (Nat.le_mul_of_pos_right _ (by omega))) hB
      have hwb : wt b ≤ B := le_trans (le_trans (Nat.le_mul_of_pos_left _ ha)
        (Nat.le_mul_of_pos_right _ (by omega))) hB
      have hax : wt (a * (x i : ℚ)) ≤ B := by
        refine le_trans (wt_mul _ _) (le_trans ?_ hB)
        rw [wt_natCast]
        calc wt a * (x i + 1) ≤ wt a * (M + 1) := Nat.mul_le_mul_left _ (by have := hx i; omega)
          _ ≤ wt a * wt b * (M + 1) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hb)
      have o1 := hcast i
      have o2 := (hop a (x i : ℚ) hwa hxi).2
      have o3 := (hop (a * (x i : ℚ)) b hax hwb).1
      simp only [evalC, fsize]
      omega
  | const c', _ => by simp [evalC]
  | add α β L R, hB => by
      have hα := one_le_wt α
      have hβ := one_le_wt β
      have hL1 := one_le_Wt L
      have hR1 := one_le_Wt R
      have hM1 : 1 ≤ (M + 1) ^ nLeaves L := Nat.one_le_pow _ _ (by omega)
      have hM2 : 1 ≤ (M + 1) ^ nLeaves R := Nat.one_le_pow _ _ (by omega)
      set XL := Wt L * (M + 1) ^ nLeaves L with hXL
      set XR := Wt R * (M + 1) ^ nLeaves R with hXR
      have hBe : wt α * wt β * (XL * XR) ≤ B := by
        refine le_trans (le_of_eq ?_) hB
        change wt α * wt β * (XL * XR) = wt α * wt β * Wt L * Wt R * (M + 1) ^ nLeaves (add α β L R)
        rw [nLeaves_add, pow_add, hXL, hXR]
        ring
      have hXL1 : 1 ≤ XL := Nat.mul_pos hL1 hM1
      have hXR1 : 1 ≤ XR := Nat.mul_pos hR1 hM2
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
      have eL := wt_evalAt_le x M hx L
      have eR := wt_evalAt_le x M hx R
      have hs : wt (evalAt x L + evalAt x R) ≤ XL * XR :=
        le_trans (wt_add _ _) (Nat.mul_le_mul eL eR)
      have hm : wt (α * (evalAt x L + evalAt x R)) ≤ B := by
        calc wt (α * (evalAt x L + evalAt x R)) ≤ wt α * (XL * XR) :=
              le_trans (wt_mul _ _) (Nat.mul_le_mul_left _ hs)
          _ ≤ wt α * wt β * (XL * XR) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hβ)
          _ ≤ B := hBe
      have cL := evalC_cost_le cm c B M x hx hop hcast L (le_trans hLB le_rfl)
      have cR := evalC_cost_le cm c B M x hx hop hcast R (le_trans hRB le_rfl)
      have o1 := (hop (evalAt x L) (evalAt x R) (le_trans eL hLB) (le_trans eR hRB)).1
      have o2 := (hop α (evalAt x L + evalAt x R) hαB (le_trans hs hLRB)).2
      have o3 := (hop (α * (evalAt x L + evalAt x R)) β hm hβB).1
      simp only [evalC, evalC_fst, fsize]
      nlinarith
  | mul α β L R, hB => by
      have hα := one_le_wt α
      have hβ := one_le_wt β
      have hL1 := one_le_Wt L
      have hR1 := one_le_Wt R
      have hM1 : 1 ≤ (M + 1) ^ nLeaves L := Nat.one_le_pow _ _ (by omega)
      have hM2 : 1 ≤ (M + 1) ^ nLeaves R := Nat.one_le_pow _ _ (by omega)
      set XL := Wt L * (M + 1) ^ nLeaves L with hXL
      set XR := Wt R * (M + 1) ^ nLeaves R with hXR
      have hBe : wt α * wt β * (XL * XR) ≤ B := by
        refine le_trans (le_of_eq ?_) hB
        change wt α * wt β * (XL * XR) = wt α * wt β * Wt L * Wt R * (M + 1) ^ nLeaves (mul α β L R)
        rw [nLeaves_mul, pow_add, hXL, hXR]
        ring
      have hXL1 : 1 ≤ XL := Nat.mul_pos hL1 hM1
      have hXR1 : 1 ≤ XR := Nat.mul_pos hR1 hM2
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
      have eL := wt_evalAt_le x M hx L
      have eR := wt_evalAt_le x M hx R
      have hs : wt (evalAt x L * evalAt x R) ≤ XL * XR :=
        le_trans (wt_mul _ _) (Nat.mul_le_mul eL eR)
      have hm : wt (α * (evalAt x L * evalAt x R)) ≤ B := by
        calc wt (α * (evalAt x L * evalAt x R)) ≤ wt α * (XL * XR) :=
              le_trans (wt_mul _ _) (Nat.mul_le_mul_left _ hs)
          _ ≤ wt α * wt β * (XL * XR) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hβ)
          _ ≤ B := hBe
      have cL := evalC_cost_le cm c B M x hx hop hcast L (le_trans hLB le_rfl)
      have cR := evalC_cost_le cm c B M x hx hop hcast R (le_trans hRB le_rfl)
      have o1 := (hop (evalAt x L) (evalAt x R) (le_trans eL hLB) (le_trans eR hRB)).2
      have o2 := (hop α (evalAt x L * evalAt x R) hαB (le_trans hs hLRB)).2
      have o3 := (hop (α * (evalAt x L * evalAt x R)) β hm hβB).1
      simp only [evalC, evalC_fst, fsize]
      nlinarith

end FWeight

section ProcWeight

theorem toPoly_proc {K : Type*} [Field K] [DecidableEq K] :
    ∀ G : Formula K, (proc G).toPoly = G.toPoly
  | const c => rfl
  | leaf i a b => by
      unfold proc
      split_ifs with h
      · rw [h]
        simp [toPoly]
      · rfl
  | add α β L R => by
      unfold proc
      split_ifs with h
      · rw [h]
        simp [toPoly]
      · rw [toPoly_combineAdd, toPoly_proc L, toPoly_proc R]
        rfl
  | mul α β L R => by
      unfold proc
      split_ifs with h
      · rw [h]
        simp [toPoly]
      · rw [toPoly_combineMul, toPoly_proc L, toPoly_proc R]
        rfl

/-- İşlenmiş çocuk sabitse, sabitin ağırlığı özgün alt formülün ağırlığını aşmaz. -/
theorem wt_of_proc_const {L : Formula ℚ} {c : ℚ} (h : proc L = const c) : wt c ≤ Wt L := by
  have hp := toPoly_proc L
  rw [h] at hp
  have hv : evalAt (fun _ => 0) L = c := by
    rw [evalAt, evalF_eq, ← hp]
    simp [toPoly]
  have := wt_evalAt_le (fun _ => 0) 0 (fun _ => le_rfl) L
  rw [hv] at this
  simpa using this

theorem le_cube {n : ℕ} (h : 1 ≤ n) : n ≤ n ^ 3 := by
  calc n = n ^ 1 := (pow_one n).symm
    _ ≤ n ^ 3 := Nat.pow_le_pow_right h (by norm_num)

theorem sq_le_cube {n : ℕ} (h : 1 ≤ n) : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right h (by norm_num)

theorem Wt_affineApply (a b : ℚ) : ∀ G : Formula ℚ,
    Wt (affineApply a b G) ≤ wt a ^ 2 * wt b * Wt G
  | leaf i a' b' => by
      change wt (a * a') * wt (a * b' + b) ≤ wt a ^ 2 * wt b * (wt a' * wt b')
      calc wt (a * a') * wt (a * b' + b) ≤ (wt a * wt a') * (wt a * wt b' * wt b) :=
            Nat.mul_le_mul (wt_mul _ _)
              (le_trans (wt_add _ _) (Nat.mul_le_mul_right _ (wt_mul _ _)))
        _ = _ := by ring
  | const c => by
      change wt (a * c + b) ≤ wt a ^ 2 * wt b * wt c
      have ha := one_le_wt a
      calc wt (a * c + b) ≤ wt a * wt c * wt b :=
            le_trans (wt_add _ _) (Nat.mul_le_mul_right _ (wt_mul _ _))
        _ ≤ wt a ^ 2 * wt c * wt b := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_right
            rw [sq]
            exact Nat.le_mul_of_pos_left _ ha
        _ = _ := by ring
  | add α β L R => by
      change wt (a * α) * wt (a * β + b) * Wt L * Wt R ≤
        wt a ^ 2 * wt b * (wt α * wt β * Wt L * Wt R)
      calc wt (a * α) * wt (a * β + b) * Wt L * Wt R
          ≤ (wt a * wt α) * (wt a * wt β * wt b) * Wt L * Wt R :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (wt_mul _ _)
              (le_trans (wt_add _ _) (Nat.mul_le_mul_right _ (wt_mul _ _)))))
        _ = _ := by ring
  | mul α β L R => by
      change wt (a * α) * wt (a * β + b) * Wt L * Wt R ≤
        wt a ^ 2 * wt b * (wt α * wt β * Wt L * Wt R)
      calc wt (a * α) * wt (a * β + b) * Wt L * Wt R
          ≤ (wt a * wt α) * (wt a * wt β * wt b) * Wt L * Wt R :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (wt_mul _ _)
              (le_trans (wt_add _ _) (Nat.mul_le_mul_right _ (wt_mul _ _)))))
        _ = _ := by ring

theorem Wt_combineAdd_le (α β : ℚ) (L R L' R' : Formula ℚ) (hL3 : Wt L' ≤ Wt L ^ 3)
    (hR3 : Wt R' ≤ Wt R ^ 3) (hLc : ∀ c, L' = const c → wt c ≤ Wt L)
    (hRc : ∀ c, R' = const c → wt c ≤ Wt R) :
    Wt (combineAdd α β L' R') ≤ (wt α * wt β * Wt L * Wt R) ^ 3 := by
  have ha := one_le_wt α
  have hb := one_le_wt β
  have hX := one_le_Wt L
  have hY := one_le_Wt R
  have hR : (wt α * wt β * Wt L * Wt R) ^ 3 = wt α ^ 3 * wt β ^ 3 * Wt L ^ 3 * Wt R ^ 3 := by ring
  have hnn : Wt (add α β L' R') ≤ (wt α * wt β * Wt L * Wt R) ^ 3 := by
    rw [hR]
    change wt α * wt β * Wt L' * Wt R' ≤ _
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_cube ha) (le_cube hb)) hL3) hR3
  have hcn : ∀ c, L' = const c → Wt (affineApply α (α * c + β) R') ≤
      (wt α * wt β * Wt L * Wt R) ^ 3 := by
    intro c h
    have hc := hLc c h
    rw [hR]
    calc Wt (affineApply α (α * c + β) R') ≤ wt α ^ 2 * wt (α * c + β) * Wt R' :=
          Wt_affineApply _ _ _
      _ ≤ wt α ^ 2 * (wt α * Wt L * wt β) * Wt R ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans (wt_add _ _)
            (Nat.mul_le_mul_right _ (le_trans (wt_mul _ _) (Nat.mul_le_mul_left _ hc))))) hR3
      _ = wt α ^ 3 * wt β * Wt L * Wt R ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_cube hb))
          (le_cube hX)) le_rfl
  have hnc : ∀ d, R' = const d → Wt (affineApply α (α * d + β) L') ≤
      (wt α * wt β * Wt L * Wt R) ^ 3 := by
    intro d h
    have hd := hRc d h
    rw [hR]
    calc Wt (affineApply α (α * d + β) L') ≤ wt α ^ 2 * wt (α * d + β) * Wt L' :=
          Wt_affineApply _ _ _
      _ ≤ wt α ^ 2 * (wt α * Wt R * wt β) * Wt L ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans (wt_add _ _)
            (Nat.mul_le_mul_right _ (le_trans (wt_mul _ _) (Nat.mul_le_mul_left _ hd))))) hL3
      _ = wt α ^ 3 * wt β * Wt L ^ 3 * Wt R := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_cube hb)) le_rfl)
          (le_cube hY)
  have hcc : ∀ c d, L' = const c → R' = const d → Wt (const (α * (c + d) + β)) ≤
      (wt α * wt β * Wt L * Wt R) ^ 3 := by
    intro c d h1 h2
    have hc := hLc c h1
    have hd := hRc d h2
    rw [hR]
    change wt (α * (c + d) + β) ≤ _
    calc wt (α * (c + d) + β) ≤ wt α * (wt c * wt d) * wt β :=
          le_trans (wt_add _ _) (Nat.mul_le_mul_right _
            (le_trans (wt_mul _ _) (Nat.mul_le_mul_left _ (wt_add _ _))))
      _ ≤ wt α * (Wt L * Wt R) * wt β :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hd))
      _ = wt α * wt β * Wt L * Wt R := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_cube ha) (le_cube hb))
          (le_cube hX)) (le_cube hY)
  cases L' with
  | const c =>
    cases R' with
    | const d => exact hcc c d rfl rfl
    | leaf _ _ _ => exact hcn c rfl
    | add _ _ _ _ => exact hcn c rfl
    | mul _ _ _ _ => exact hcn c rfl
  | leaf _ _ _ =>
    cases R' with
    | const d => exact hnc d rfl
    | leaf _ _ _ => exact hnn
    | add _ _ _ _ => exact hnn
    | mul _ _ _ _ => exact hnn
  | add _ _ _ _ =>
    cases R' with
    | const d => exact hnc d rfl
    | leaf _ _ _ => exact hnn
    | add _ _ _ _ => exact hnn
    | mul _ _ _ _ => exact hnn
  | mul _ _ _ _ =>
    cases R' with
    | const d => exact hnc d rfl
    | leaf _ _ _ => exact hnn
    | add _ _ _ _ => exact hnn
    | mul _ _ _ _ => exact hnn

theorem Wt_combineMul_le (α β : ℚ) (L R L' R' : Formula ℚ) (hL3 : Wt L' ≤ Wt L ^ 3)
    (hR3 : Wt R' ≤ Wt R ^ 3) (hLc : ∀ c, L' = const c → wt c ≤ Wt L)
    (hRc : ∀ c, R' = const c → wt c ≤ Wt R) :
    Wt (combineMul α β L' R') ≤ (wt α * wt β * Wt L * Wt R) ^ 3 := by
  have ha := one_le_wt α
  have hb := one_le_wt β
  have hX := one_le_Wt L
  have hY := one_le_Wt R
  have hR : (wt α * wt β * Wt L * Wt R) ^ 3 = wt α ^ 3 * wt β ^ 3 * Wt L ^ 3 * Wt R ^ 3 := by ring
  have hnn : Wt (mul α β L' R') ≤ (wt α * wt β * Wt L * Wt R) ^ 3 := by
    rw [hR]
    change wt α * wt β * Wt L' * Wt R' ≤ _
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_cube ha) (le_cube hb)) hL3) hR3
  have hcn : ∀ c, L' = const c → Wt (affineApply (α * c) β R') ≤
      (wt α * wt β * Wt L * Wt R) ^ 3 := by
    intro c h
    have hc := hLc c h
    rw [hR]
    calc Wt (affineApply (α * c) β R') ≤ wt (α * c) ^ 2 * wt β * Wt R' := Wt_affineApply _ _ _
      _ ≤ (wt α * Wt L) ^ 2 * wt β * Wt R ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (le_trans (wt_mul _ _) (Nat.mul_le_mul_left _ hc)) 2)) hR3
      _ = wt α ^ 2 * wt β * Wt L ^ 2 * Wt R ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sq_le_cube ha) (le_cube hb))
          (sq_le_cube hX)) le_rfl
  have hnc : ∀ d, R' = const d → Wt (affineApply (α * d) β L') ≤
      (wt α * wt β * Wt L * Wt R) ^ 3 := by
    intro d h
    have hd := hRc d h
    rw [hR]
    calc Wt (affineApply (α * d) β L') ≤ wt (α * d) ^ 2 * wt β * Wt L' := Wt_affineApply _ _ _
      _ ≤ (wt α * Wt R) ^ 2 * wt β * Wt L ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (le_trans (wt_mul _ _) (Nat.mul_le_mul_left _ hd)) 2)) hL3
      _ = wt α ^ 2 * wt β * Wt L ^ 3 * Wt R ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sq_le_cube ha) (le_cube hb))
          le_rfl) (sq_le_cube hY)
  have hcc : ∀ c d, L' = const c → R' = const d → Wt (const (α * (c * d) + β)) ≤
      (wt α * wt β * Wt L * Wt R) ^ 3 := by
    intro c d h1 h2
    have hc := hLc c h1
    have hd := hRc d h2
    rw [hR]
    change wt (α * (c * d) + β) ≤ _
    calc wt (α * (c * d) + β) ≤ wt α * (wt c * wt d) * wt β :=
          le_trans (wt_add _ _) (Nat.mul_le_mul_right _
            (le_trans (wt_mul _ _) (Nat.mul_le_mul_left _ (wt_mul _ _))))
      _ ≤ wt α * (Wt L * Wt R) * wt β :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hd))
      _ = wt α * wt β * Wt L * Wt R := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_cube ha) (le_cube hb))
          (le_cube hX)) (le_cube hY)
  cases L' with
  | const c =>
    cases R' with
    | const d => exact hcc c d rfl rfl
    | leaf _ _ _ => exact hcn c rfl
    | add _ _ _ _ => exact hcn c rfl
    | mul _ _ _ _ => exact hcn c rfl
  | leaf _ _ _ =>
    cases R' with
    | const d => exact hnc d rfl
    | leaf _ _ _ => exact hnn
    | add _ _ _ _ => exact hnn
    | mul _ _ _ _ => exact hnn
  | add _ _ _ _ =>
    cases R' with
    | const d => exact hnc d rfl
    | leaf _ _ _ => exact hnn
    | add _ _ _ _ => exact hnn
    | mul _ _ _ _ => exact hnn
  | mul _ _ _ _ =>
    cases R' with
    | const d => exact hnc d rfl
    | leaf _ _ _ => exact hnn
    | add _ _ _ _ => exact hnn
    | mul _ _ _ _ => exact hnn

/-- **İşlenmiş formülün ağırlığı.** `Wt (proc G) ≤ Wt G ^ 3`, `Wt (procIn G) ≤ Wt G ^ 3`. -/
theorem Wt_proc : ∀ G : Formula ℚ, Wt (proc G) ≤ Wt G ^ 3 ∧ Wt (procIn G) ≤ Wt G ^ 3
  | const c => ⟨le_cube (one_le_wt c), le_cube (one_le_wt c)⟩
  | leaf i a b => by
      have h1 := one_le_Wt (leaf i a b)
      refine ⟨?_, le_cube h1⟩
      unfold proc
      split_ifs
      · change wt 0 ≤ _
        rw [wt_zero]
        exact Nat.one_le_pow _ _ h1
      · exact le_cube h1
  | add α β L R => by
      have IL := Wt_proc L
      have IR := Wt_proc R
      have hin : Wt (procIn (add α β L R)) ≤ Wt (add α β L R) ^ 3 :=
        Wt_combineAdd_le α β L R (proc L) (proc R) IL.1 IR.1 (fun _ h => wt_of_proc_const h)
          (fun _ h => wt_of_proc_const h)
      refine ⟨?_, hin⟩
      unfold proc
      split_ifs
      · change wt 0 ≤ _
        rw [wt_zero]
        exact Nat.one_le_pow _ _ (one_le_Wt _)
      · exact hin
  | mul α β L R => by
      have IL := Wt_proc L
      have IR := Wt_proc R
      have hin : Wt (procIn (mul α β L R)) ≤ Wt (mul α β L R) ^ 3 :=
        Wt_combineMul_le α β L R (proc L) (proc R) IL.1 IR.1 (fun _ h => wt_of_proc_const h)
          (fun _ h => wt_of_proc_const h)
      refine ⟨?_, hin⟩
      unfold proc
      split_ifs
      · change wt 0 ≤ _
        rw [wt_zero]
        exact Nat.one_le_pow _ _ (one_le_Wt _)
      · exact hin

theorem nLeaves_combineAdd {K : Type*} [Field K] (α β : K) (L R : Formula K) :
    nLeaves (combineAdd α β L R) ≤ nLeaves L + nLeaves R := by
  cases L <;> cases R <;> simp [combineAdd, nLeaves, leafList, leafList_affineApply] <;> omega

theorem nLeaves_combineMul {K : Type*} [Field K] (α β : K) (L R : Formula K) :
    nLeaves (combineMul α β L R) ≤ nLeaves L + nLeaves R := by
  cases L <;> cases R <;> simp [combineMul, nLeaves, leafList, leafList_affineApply] <;> omega

theorem nLeaves_proc {K : Type*} [Field K] [DecidableEq K] :
    ∀ G : Formula K, nLeaves (proc G) ≤ nLeaves G ∧ nLeaves (procIn G) ≤ nLeaves G
  | const c => ⟨le_rfl, le_rfl⟩
  | leaf i a b => by
      refine ⟨?_, le_rfl⟩
      unfold proc
      split_ifs <;> simp [nLeaves, leafList]
  | add α β L R => by
      have IL := nLeaves_proc L
      have IR := nLeaves_proc R
      have hin : nLeaves (procIn (add α β L R)) ≤ nLeaves (add α β L R) := by
        rw [nLeaves_add]
        exact le_trans (nLeaves_combineAdd _ _ _ _) (Nat.add_le_add IL.1 IR.1)
      refine ⟨?_, hin⟩
      unfold proc
      split_ifs
      · simp [nLeaves, leafList]
      · exact hin
  | mul α β L R => by
      have IL := nLeaves_proc L
      have IR := nLeaves_proc R
      have hin : nLeaves (procIn (mul α β L R)) ≤ nLeaves (mul α β L R) := by
        rw [nLeaves_mul]
        exact le_trans (nLeaves_combineMul _ _ _ _) (Nat.add_le_add IL.1 IR.1)
      refine ⟨?_, hin⟩
      unfold proc
      split_ifs
      · simp [nLeaves, leafList]
      · exact hin

end ProcWeight

section BitModel

/-- **Bit maliyet modeli (rasyonel girdiler).** Toplama/çarpma `(bits a + bits b + 1)²`
(okul çarpması ve Öklid ebob'u, sabit çarpan 1'e normalize), sıfır sınaması `bits + 1`,
`ℕ → ℚ` dönüşümü `size + 1`, doğal sayı işlemi `(size + 1)²`. -/
def bitCM : CostModel ℚ where
  cast n := Nat.size n + 1
  add a b := (bits a + bits b + 1) ^ 2
  mul a b := (bits a + bits b + 1) ^ 2
  test a := bits a + 1
  nat m := (Nat.size m + 1) ^ 2

/-- Ağırlığı `≤ B` olan işlenenler için işlem başı bedel sınırı. -/
def opBound (B : ℕ) : ℕ := (4 * Nat.size B + 1) ^ 2

theorem le_opBound {n B : ℕ} (h : n ≤ 4 * Nat.size B + 1) : n ≤ opBound B := by
  unfold opBound
  calc n ≤ 4 * Nat.size B + 1 := h
    _ ≤ (4 * Nat.size B + 1) ^ 2 := by
        rw [sq]
        exact Nat.le_mul_of_pos_left _ (by omega)

theorem bitCM_op (B : ℕ) (a b : ℚ) (ha : wt a ≤ B) (hb : wt b ≤ B) :
    bitCM.add a b ≤ opBound B ∧ bitCM.mul a b ≤ opBound B := by
  have h1 := bits_le a
  have h2 := bits_le b
  have h3 := Nat.size_le_size ha
  have h4 := Nat.size_le_size hb
  have : bits a + bits b + 1 ≤ 4 * Nat.size B + 1 := by omega
  exact ⟨Nat.pow_le_pow_left this 2, Nat.pow_le_pow_left this 2⟩

theorem bitCM_test (B : ℕ) (a : ℚ) (ha : wt a ≤ B) : bitCM.test a ≤ opBound B := by
  have h1 := bits_le a
  have h3 := Nat.size_le_size ha
  exact le_opBound (by change bits a + 1 ≤ _; omega)

theorem bitCM_cast (B n : ℕ) (hn : n ≤ B) : bitCM.cast n ≤ opBound B := by
  have := Nat.size_le_size hn
  exact le_opBound (by change Nat.size n + 1 ≤ _; omega)

theorem bitCM_nat (B m : ℕ) (hm : m ≤ B) : bitCM.nat m ≤ opBound B := by
  have := Nat.size_le_size hm
  change (Nat.size m + 1) ^ 2 ≤ (4 * Nat.size B + 1) ^ 2
  exact Nat.pow_le_pow_left (by omega) 2

theorem factor4 {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    a ≤ a * b * c * d ∧ b ≤ a * b * c * d ∧ c ≤ a * b * c * d ∧ d ≤ a * b * c * d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.mul_pos ha hb, Nat.mul_pos (Nat.mul_pos ha hb) hc]

theorem affineApplyC_cost (cm : CostModel ℚ) (c0 B : ℕ)
    (hop : ∀ a b : ℚ, wt a ≤ B → wt b ≤ B → cm.add a b ≤ c0 ∧ cm.mul a b ≤ c0)
    (a b : ℚ) (G : Formula ℚ) (ha : wt a ≤ B) (hb : wt b ≤ B) (hG : wt a * Wt G ≤ B) :
    (affineApplyC cm a b G).snd ≤ 3 * c0 := by
  have ha1 := one_le_wt a
  have hGB : Wt G ≤ B := le_trans (Nat.le_mul_of_pos_left _ ha1) hG
  cases G with
  | leaf i a' b' =>
      have h1 := one_le_wt a'
      have h2 := one_le_wt b'
      have hGB' : wt a' * wt b' ≤ B := hGB
      have hG' : wt a * (wt a' * wt b') ≤ B := hG
      have ha' : wt a' ≤ B := le_trans (Nat.le_mul_of_pos_right _ h2) hGB'
      have hb' : wt b' ≤ B := le_trans (Nat.le_mul_of_pos_left _ h1) hGB'
      have hab' : wt (a * b') ≤ B := le_trans (wt_mul _ _)
        (le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h1)) hG')
      have o1 := (hop a a' ha ha').2
      have o2 := (hop a b' ha hb').2
      have o3 := (hop (a * b') b hab' hb).1
      simp only [affineApplyC]
      omega
  | const c =>
      have hG' : wt a * wt c ≤ B := hG
      have hcB : wt c ≤ B := hGB
      have hac : wt (a * c) ≤ B := le_trans (wt_mul _ _) hG'
      have o1 := (hop a c ha hcB).2
      have o2 := (hop (a * c) b hac hb).1
      simp only [affineApplyC]
      omega
  | add α' β' L R =>
      have hG' : wt a * (wt α' * wt β' * Wt L * Wt R) ≤ B := hG
      obtain ⟨f1, f2, -, -⟩ := factor4 (one_le_wt α') (one_le_wt β') (one_le_Wt L) (one_le_Wt R)
      have hα' : wt α' ≤ B := le_trans f1 hGB
      have hβ' : wt β' ≤ B := le_trans f2 hGB
      have haβ : wt (a * β') ≤ B := le_trans (wt_mul _ _) (le_trans (Nat.mul_le_mul_left _ f2) hG')
      have o1 := (hop a α' ha hα').2
      have o2 := (hop a β' ha hβ').2
      have o3 := (hop (a * β') b haβ hb).1
      simp only [affineApplyC]
      omega
  | mul α' β' L R =>
      have hG' : wt a * (wt α' * wt β' * Wt L * Wt R) ≤ B := hG
      obtain ⟨f1, f2, -, -⟩ := factor4 (one_le_wt α') (one_le_wt β') (one_le_Wt L) (one_le_Wt R)
      have hα' : wt α' ≤ B := le_trans f1 hGB
      have hβ' : wt β' ≤ B := le_trans f2 hGB
      have haβ : wt (a * β') ≤ B := le_trans (wt_mul _ _) (le_trans (Nat.mul_le_mul_left _ f2) hG')
      have o1 := (hop a α' ha hα').2
      have o2 := (hop a β' ha hβ').2
      have o3 := (hop (a * β') b haβ hb).1
      simp only [affineApplyC]
      omega

theorem cube_facts {T B : ℕ} (hT : 1 ≤ T) (hTB : T ^ 3 ≤ B) :
    T ≤ B ∧ T * T ≤ B ∧ T * T * T ≤ B := by
  have e : T ^ 3 = T * T * T := by ring
  rw [e] at hTB
  refine ⟨le_trans ?_ hTB, le_trans ?_ hTB, hTB⟩
  · nlinarith [Nat.mul_pos hT hT]
  · nlinarith [Nat.mul_pos hT hT]

theorem combineAddC_cost (cm : CostModel ℚ) (c0 T B : ℕ)
    (hop : ∀ a b : ℚ, wt a ≤ B → wt b ≤ B → cm.add a b ≤ c0 ∧ cm.mul a b ≤ c0)
    (hT : 1 ≤ T) (hTB : T ^ 3 ≤ B) (α β : ℚ) (L' R' : Formula ℚ) (hα : wt α ≤ T)
    (hβ : wt β ≤ T) (hL : Wt L' ≤ T) (hR : Wt R' ≤ T) :
    (combineAddC cm α β L' R').snd ≤ 5 * c0 := by
  obtain ⟨h1, h2, h3⟩ := cube_facts hT hTB
  have hcc : ∀ c d, L' = const c → R' = const d →
      cm.add c d + cm.mul α (c + d) + cm.add (α * (c + d)) β ≤ 5 * c0 := by
    intro c d e1 e2
    subst e1 e2
    have hc : wt c ≤ T := hL
    have hd : wt d ≤ T := hR
    have hs : wt (c + d) ≤ T * T := le_trans (wt_add _ _) (Nat.mul_le_mul hc hd)
    have hm : wt (α * (c + d)) ≤ T * T * T := by
      refine le_trans (wt_mul _ _) (le_trans (Nat.mul_le_mul hα hs) (le_of_eq (by ring)))
    have o1 := (hop c d (le_trans hc h1) (le_trans hd h1)).1
    have o2 := (hop α (c + d) (le_trans hα h1) (le_trans hs h2)).2
    have o3 := (hop (α * (c + d)) β (le_trans hm h3) (le_trans hβ h1)).1
    omega
  have hcn : ∀ c, L' = const c →
      cm.mul α c + cm.add (α * c) β + (affineApplyC cm α (α * c + β) R').snd ≤ 5 * c0 := by
    intro c e1
    subst e1
    have hc : wt c ≤ T := hL
    have hm : wt (α * c) ≤ T * T := le_trans (wt_mul _ _) (Nat.mul_le_mul hα hc)
    have hb : wt (α * c + β) ≤ T * T * T := le_trans (wt_add _ _) (Nat.mul_le_mul hm hβ)
    have o1 := (hop α c (le_trans hα h1) (le_trans hc h1)).2
    have o2 := (hop (α * c) β (le_trans hm h2) (le_trans hβ h1)).1
    have o3 := affineApplyC_cost cm c0 B hop α (α * c + β) R' (le_trans hα h1) (le_trans hb h3)
      (le_trans (Nat.mul_le_mul hα hR) h2)
    omega
  have hnc : ∀ d, R' = const d →
      cm.mul α d + cm.add (α * d) β + (affineApplyC cm α (α * d + β) L').snd ≤ 5 * c0 := by
    intro d e2
    subst e2
    have hd : wt d ≤ T := hR
    have hm : wt (α * d) ≤ T * T := le_trans (wt_mul _ _) (Nat.mul_le_mul hα hd)
    have hb : wt (α * d + β) ≤ T * T * T := le_trans (wt_add _ _) (Nat.mul_le_mul hm hβ)
    have o1 := (hop α d (le_trans hα h1) (le_trans hd h1)).2
    have o2 := (hop (α * d) β (le_trans hm h2) (le_trans hβ h1)).1
    have o3 := affineApplyC_cost cm c0 B hop α (α * d + β) L' (le_trans hα h1) (le_trans hb h3)
      (le_trans (Nat.mul_le_mul hα hL) h2)
    omega
  cases L' with
  | const c =>
    cases R' with
    | const d => exact hcc c d rfl rfl
    | leaf _ _ _ => exact hcn c rfl
    | add _ _ _ _ => exact hcn c rfl
    | mul _ _ _ _ => exact hcn c rfl
  | leaf _ _ _ =>
    cases R' with
    | const d => exact hnc d rfl
    | leaf _ _ _ => exact Nat.zero_le _
    | add _ _ _ _ => exact Nat.zero_le _
    | mul _ _ _ _ => exact Nat.zero_le _
  | add _ _ _ _ =>
    cases R' with
    | const d => exact hnc d rfl
    | leaf _ _ _ => exact Nat.zero_le _
    | add _ _ _ _ => exact Nat.zero_le _
    | mul _ _ _ _ => exact Nat.zero_le _
  | mul _ _ _ _ =>
    cases R' with
    | const d => exact hnc d rfl
    | leaf _ _ _ => exact Nat.zero_le _
    | add _ _ _ _ => exact Nat.zero_le _
    | mul _ _ _ _ => exact Nat.zero_le _

theorem combineMulC_cost (cm : CostModel ℚ) (c0 T B : ℕ)
    (hop : ∀ a b : ℚ, wt a ≤ B → wt b ≤ B → cm.add a b ≤ c0 ∧ cm.mul a b ≤ c0)
    (hT : 1 ≤ T) (hTB : T ^ 3 ≤ B) (α β : ℚ) (L' R' : Formula ℚ) (hα : wt α ≤ T)
    (hβ : wt β ≤ T) (hL : Wt L' ≤ T) (hR : Wt R' ≤ T) :
    (combineMulC cm α β L' R').snd ≤ 5 * c0 := by
  obtain ⟨h1, h2, h3⟩ := cube_facts hT hTB
  have hcc : ∀ c d, L' = const c → R' = const d →
      cm.mul c d + cm.mul α (c * d) + cm.add (α * (c * d)) β ≤ 5 * c0 := by
    intro c d e1 e2
    subst e1 e2
    have hc : wt c ≤ T := hL
    have hd : wt d ≤ T := hR
    have hs : wt (c * d) ≤ T * T := le_trans (wt_mul _ _) (Nat.mul_le_mul hc hd)
    have hm : wt (α * (c * d)) ≤ T * T * T := by
      refine le_trans (wt_mul _ _) (le_trans (Nat.mul_le_mul hα hs) (le_of_eq (by ring)))
    have o1 := (hop c d (le_trans hc h1) (le_trans hd h1)).2
    have o2 := (hop α (c * d) (le_trans hα h1) (le_trans hs h2)).2
    have o3 := (hop (α * (c * d)) β (le_trans hm h3) (le_trans hβ h1)).1
    omega
  have hcn : ∀ c, L' = const c →
      cm.mul α c + (affineApplyC cm (α * c) β R').snd ≤ 5 * c0 := by
    intro c e1
    subst e1
    have hc : wt c ≤ T := hL
    have hm : wt (α * c) ≤ T * T := le_trans (wt_mul _ _) (Nat.mul_le_mul hα hc)
    have o1 := (hop α c (le_trans hα h1) (le_trans hc h1)).2
    have o3 := affineApplyC_cost cm c0 B hop (α * c) β R' (le_trans hm h2) (le_trans hβ h1)
      (le_trans (Nat.mul_le_mul hm hR) h3)
    omega
  have hnc : ∀ d, R' = const d →
      cm.mul α d + (affineApplyC cm (α * d) β L').snd ≤ 5 * c0 := by
    intro d e2
    subst e2
    have hd : wt d ≤ T := hR
    have hm : wt (α * d) ≤ T * T := le_trans (wt_mul _ _) (Nat.mul_le_mul hα hd)
    have o1 := (hop α d (le_trans hα h1) (le_trans hd h1)).2
    have o3 := affineApplyC_cost cm c0 B hop (α * d) β L' (le_trans hm h2) (le_trans hβ h1)
      (le_trans (Nat.mul_le_mul hm hL) h3)
    omega
  cases L' with
  | const c =>
    cases R' with
    | const d => exact hcc c d rfl rfl
    | leaf _ _ _ => exact hcn c rfl
    | add _ _ _ _ => exact hcn c rfl
    | mul _ _ _ _ => exact hcn c rfl
  | leaf _ _ _ =>
    cases R' with
    | const d => exact hnc d rfl
    | leaf _ _ _ => exact Nat.zero_le _
    | add _ _ _ _ => exact Nat.zero_le _
    | mul _ _ _ _ => exact Nat.zero_le _
  | add _ _ _ _ =>
    cases R' with
    | const d => exact hnc d rfl
    | leaf _ _ _ => exact Nat.zero_le _
    | add _ _ _ _ => exact Nat.zero_le _
    | mul _ _ _ _ => exact Nat.zero_le _
  | mul _ _ _ _ =>
    cases R' with
    | const d => exact hnc d rfl
    | leaf _ _ _ => exact Nat.zero_le _
    | add _ _ _ _ => exact Nat.zero_le _
    | mul _ _ _ _ => exact Nat.zero_le _

/-- `opBound B` için `size B` sınırı. -/
theorem size_B_le (F : Formula ℚ) (M : ℕ) :
    Nat.size ((Wt F ^ 3) ^ 3 * (M + 1) ^ fsize F) ≤ 9 * coefBits F + fsize F * (M + 1) + 5 := by
  have h1 := size_mul_le ((Wt F ^ 3) ^ 3) ((M + 1) ^ fsize F)
  have h2 := size_pow_le (Wt F ^ 3) 3
  have h3 := size_pow_le (Wt F) 3
  have h4 := size_Wt_le F
  have h5 := size_pow_le (M + 1) (fsize F)
  have h6 : fsize F * Nat.size (M + 1) ≤ fsize F * (M + 1) :=
    Nat.mul_le_mul_left _ (size_le_self _)
  omega

/-- **Bit karmaşıklığı (D).** Rasyonel katsayılı formülde uygulanan algoritmanın toplam bit
bedeli `≤ unitPoly k s · (4·(9·coefBits + s·(M+1) + 5) + 1)²`, `M = (s+1)³(k+1)`. -/
theorem pitRun_bit_le (F : Formula ℚ) :
    (pitRun bitCM F).snd ≤ unitPoly (maxReads F) (fsize F) *
      (4 * (9 * coefBits F + fsize F * ((fsize F + 1) ^ 3 * (maxReads F + 1) + 1) + 5) +
        1) ^ 2 := by
  have hs1 : 1 ≤ fsize F := one_le_fsize F
  have hW1 : 1 ≤ Wt F := one_le_Wt F
  have hT1 : 1 ≤ Wt F ^ 3 := Nat.one_le_pow _ _ hW1
  set M := (fsize F + 1) ^ 3 * (maxReads F + 1) with hM
  set T := Wt F ^ 3 with hT
  set B := T ^ 3 * (M + 1) ^ fsize F with hB
  have hM1 : 1 ≤ (M + 1) ^ fsize F := Nat.one_le_pow _ _ (by omega)
  have hT3 : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ hT1
  have hTB : T ^ 3 ≤ B := Nat.le_mul_of_pos_right _ hM1
  have hMB : M + 1 ≤ B := by
    calc M + 1 = (M + 1) ^ 1 := (pow_one _).symm
      _ ≤ (M + 1) ^ fsize F := Nat.pow_le_pow_right (by omega) hs1
      _ ≤ B := Nat.le_mul_of_pos_left _ hT3
  set c0 := opBound B with hc0
  let Good : Formula ℚ → Prop := fun H => Wt H ≤ T ^ 3 ∧ nLeaves H ≤ fsize F
  have hGsub : ∀ H, Good H → ∀ H' ∈ H.subs, Good H' := by
    intro H hH H' h
    obtain ⟨w1, w2⟩ := Wt_le_of_mem_subs h
    exact ⟨le_trans w1 hH.1, le_trans w2 hH.2⟩
  have hev : ∀ H, Good H → ∀ x : ℕ → ℕ, (∀ j, x j ≤ M) →
      (testC bitCM x H).snd ≤ 4 * fsize H * c0 := by
    intro H hH x hx
    have hWB : Wt H * (M + 1) ^ nLeaves H ≤ B :=
      Nat.mul_le_mul hH.1 (Nat.pow_le_pow_right (by omega) hH.2)
    have hcast : ∀ j, bitCM.cast (x j) ≤ c0 := fun j => bitCM_cast B _ (by have := hx j; omega)
    have h1 := evalC_cost_le bitCM c0 B M x hx (bitCM_op B) hcast H hWB
    have h2 : bitCM.test (evalC bitCM x H).fst ≤ c0 := by
      rw [evalC_fst]
      exact bitCM_test B _ (le_trans (wt_evalAt_le x M hx H) hWB)
    have h3 : c0 ≤ fsize H * c0 := Nat.le_mul_of_pos_left _ (one_le_fsize H)
    simp only [testC]
    nlinarith
  have hnat : ∀ m ≤ M, bitCM.nat m ≤ c0 := fun m hm => bitCM_nat B m (by omega)
  have hgood : ∀ G' ∈ F.subs, Good (procIn G') ∧ Good (proc G') ∧
      combCost bitCM G' ≤ 5 * c0 := by
    intro G' hG'
    obtain ⟨w1, w2⟩ := Wt_le_of_mem_subs hG'
    have hnF := nLeaves_le_fsize F
    have hTT : T ≤ T ^ 3 := le_cube hT1
    have hP := Wt_proc G'
    have hN := nLeaves_proc G'
    have hG3 : Wt G' ^ 3 ≤ T := Nat.pow_le_pow_left w1 3
    refine ⟨⟨le_trans (le_trans hP.2 hG3) hTT, by omega⟩,
      ⟨le_trans (le_trans hP.1 hG3) hTT, by omega⟩, ?_⟩
    have hWT : Wt G' ≤ T := le_trans (le_cube (one_le_Wt G')) hG3
    cases G' with
    | leaf _ _ _ => simp [combCost]
    | const _ => simp [combCost]
    | add α β L R =>
        obtain ⟨f1, f2, f3, f4⟩ := factor4 (one_le_wt α) (one_le_wt β) (one_le_Wt L)
          (one_le_Wt R)
        have hW : Wt (add α β L R) = wt α * wt β * Wt L * Wt R := rfl
        rw [hW] at hWT w1
        have hLT : Wt (proc L) ≤ T := le_trans (Wt_proc L).1
          (Nat.pow_le_pow_left (le_trans f3 w1) 3)
        have hRT : Wt (proc R) ≤ T := le_trans (Wt_proc R).1
          (Nat.pow_le_pow_left (le_trans f4 w1) 3)
        exact combineAddC_cost bitCM c0 T B (bitCM_op B) hT1 hTB α β _ _ (le_trans f1 hWT)
          (le_trans f2 hWT) hLT hRT
    | mul α β L R =>
        obtain ⟨f1, f2, f3, f4⟩ := factor4 (one_le_wt α) (one_le_wt β) (one_le_Wt L)
          (one_le_Wt R)
        have hW : Wt (mul α β L R) = wt α * wt β * Wt L * Wt R := rfl
        rw [hW] at hWT w1
        have hLT : Wt (proc L) ≤ T := le_trans (Wt_proc L).1
          (Nat.pow_le_pow_left (le_trans f3 w1) 3)
        have hRT : Wt (proc R) ≤ T := le_trans (Wt_proc R).1
          (Nat.pow_le_pow_left (le_trans f4 w1) 3)
        exact combineMulC_cost bitCM c0 T B (bitCM_op B) hT1 hTB α β _ _ (le_trans f1 hWT)
          (le_trans f2 hWT) hLT hRT
  have hrun := pitRun_cost bitCM c0 Good F hGsub hev hnat hgood
  have hn := length_varList_le F
  have hL : (hitList2 (maxReads F) (neff (maxReads F) (varList F).length) (varList F)).length ≤
      NK (maxReads F) * ((fsize F + 1) * (maxReads F + 1)) ^ NK (maxReads F) := by
    refine le_trans (length_hitList2_le _ _ _) ?_
    have hNE := neff_le (maxReads F) (varList F).length
    apply Nat.mul_le_mul hNE
    calc (((varList F).length + 1) * (maxReads F + 1)) ^ neff (maxReads F) (varList F).length
        ≤ ((fsize F + 1) * (maxReads F + 1)) ^ neff (maxReads F) (varList F).length :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
      _ ≤ ((fsize F + 1) * (maxReads F + 1)) ^ NK (maxReads F) :=
          Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hNE
  have hU := unit_arith _ _ _ _ hn hL
  have hcb : c0 ≤ (4 * (9 * coefBits F + fsize F * (M + 1) + 5) + 1) ^ 2 := by
    rw [hc0]
    unfold opBound
    have h := size_B_le F M
    rw [← hT, ← hB] at h
    exact Nat.pow_le_pow_left (by omega) 2
  calc (pitRun bitCM F).snd
      ≤ c0 * ((maxReads F + 6) * ((varList F).length + 1) + fsize F * gateB (fsize F)
          (hitList2 (maxReads F) (neff (maxReads F) (varList F).length) (varList F)).length
          + 4) := by
        refine le_trans hrun (le_of_eq ?_)
        ring
    _ ≤ c0 * unitPoly (maxReads F) (fsize F) := Nat.mul_le_mul_left _ hU
    _ ≤ (4 * (9 * coefBits F + fsize F * (M + 1) + 5) + 1) ^ 2 *
          unitPoly (maxReads F) (fsize F) := Nat.mul_le_mul_right _ hcb
    _ = _ := by rw [hM]; ring

end BitModel

end Formula

end NexusPit
