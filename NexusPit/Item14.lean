import NexusPit.Mach6

/-!
NEXUS-PIT — NX-094: nihai teoremler (standart maliyet semantiği).

Uygulanan algoritma `pitM mc F`: özgün etiketleri toplar, tekrarları atar, değişkenleri
ardışık indislere taşır, `k`'yı sayar, `N_eff`'i doygun hesaplar, sınırlı destekli vuruş
noktalarını doğrudan üretir ve ÖZGÜN formül ağacını sadeleştirilmemiş kesirlerle açık liste
noktalarında değerlendirir. Her temel işlem (kesir/tam sayı aritmetiği, karşılaştırma, liste
dizini okuma, hücre yazma, kopyalama, dolaşma) `MCost` ile bedellendirilir.

* `pitM_correct`: `(pitM mc F).fst = true ↔ F.toPoly = 0` (her `mc` için).
* `pitM_std_le`: standart log-maliyetli modelde toplam bedel `≤ cStd F · totB …`.
* `pitM_arith_le`: kesir işlemi sayısı `≤ 13(s+1)²H + 24(s+1)⁵` (`O(s²H + s⁵)`).
* `pitM_std_poly`: her sabit `k` için `∃ C e`, read-k her formülde
  bedel `≤ C·(inSize F + 1)^e`; `inSize` = düğüm sayısı + katsayı bitleri + etiket bitleri.
* Read-5: `pitM_std_read5`.

SINIR: maliyetler bir maliyet SEMANTİĞİDİR (log-maliyetli RAM'e karşılık gelen); bir Turing
makinesi ya da RAM yorumlayıcısı formelleştirilmedi. Tam formel P sınıfı sonucu İLAN EDİLMEZ.
-/

namespace NexusPit

namespace Formula

section Concrete

/-- En büyük özgün etiket. -/
def maxLab (F : Formula ℚ) : ℕ := (labels F).foldl (fun m i => max m (id i)) 0

/-- Etiketlerin bit uzunlukları (+1) toplamı. -/
def labBits (F : Formula ℚ) : ℕ := ((labels F).map (fun j => Nat.size j + 1)).sum

/-- **Standart girdi boyu**: düğüm sayısı + katsayı bitleri + etiket bitleri. -/
def inSize (F : Formula ℚ) : ℕ := fsize F + coefBits F + labBits F

/-- Değişken sayısı. -/
def nOf (F : Formula ℚ) : ℕ := (uniq [] (labels F)).length
/-- Ardışık indisli formül. -/
def GOf (F : Formula ℚ) : Formula ℚ := F.relabel (fun j => (uniq [] (labels F)).idxOf j)
/-- Kullanılan okuma sınırı. -/
def kStd (F : Formula ℚ) : ℕ := kOf (GOf F) (nOf F)
/-- Destek bütçesi `N_eff − 1`. -/
def bStd (F : Formula ℚ) : ℕ := neff (kStd F) (nOf F) - 1
/-- Vuruş noktası sayısı. -/
def HStd (F : Formula ℚ) : ℕ := (pts (kStd F) (nOf F) (bStd F)).length
/-- Doğal sayı sınırı. -/
def MStd (F : Formula ℚ) : ℕ := (fsize F + 1) ^ 3 * (kStd F + 1) + (fsize F + 1) ^ 2
/-- Kesir ağırlığı sınırı. -/
def BStd (F : Formula ℚ) : ℕ := Wt F * (MStd F + 1) ^ fsize F
/-- Etiket sınırı. -/
def LabStd (F : Formula ℚ) : ℕ := maxLab F + MStd F
/-- İşlem başı bedel sınırı (standart model). -/
def cStd (F : Formula ℚ) : ℕ := (4 * Nat.size (BStd F + MStd F + LabStd F) + nOf F + 6) ^ 2

theorem le_maxLab {F : Formula ℚ} {j : ℕ} (hj : j ∈ F.leafVars) : j ≤ maxLab F :=
  (foldl_max_ge id (labels F) 0).2 j (mem_labels.mpr hj)

theorem nOf_le (F : Formula ℚ) : nOf F ≤ fsize F :=
  le_trans (length_uniq_labels F) (nLeaves_le_fsize F)

/-- **Standart modelde toplam bedel.** -/
theorem pitM_std_le (F : Formula ℚ) :
    (pitM stdMC F).snd ≤ cStd F * totB (fsize F) (nOf F) (kStd F) (bStd F) (HStd F) := by
  have hn := nOf_le F
  have hs1 : fsize F * fsize F * fsize F ≤ (fsize F + 1) ^ 3 := by
    have := Nat.pow_le_pow_left (show fsize F ≤ fsize F + 1 by omega) 3
    have e : fsize F ^ 3 = fsize F * fsize F * fsize F := by ring
    omega
  have hs2 : fsize F * fsize F ≤ (fsize F + 1) ^ 2 := by
    have := Nat.pow_le_pow_left (show fsize F ≤ fsize F + 1 by omega) 2
    have e : fsize F ^ 2 = fsize F * fsize F := by ring
    omega
  have hn2 : (nOf F + 1) * (nOf F + 1) ≤ (fsize F + 1) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hk1 : kStd F + 1 ≤ (fsize F + 1) ^ 3 * (kStd F + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
  exact pitM_cost_le stdMC (BStd F) (MStd F) (LabStd F) (cStd F) F (stdMC_bnd _ _ _ _)
    (fun j hj => le_trans (le_maxLab hj) (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
    (by
      have := Nat.mul_le_mul hs1 (show kStd F ≤ kStd F + 1 by omega)
      unfold MStd kStd GOf nOf at *
      omega)
    (by unfold MStd nOf at *; omega)
    (by unfold MStd kStd GOf nOf at *; omega)
    (by unfold MStd; nlinarith)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (nLeaves_le_fsize F)))

end Concrete

section Arith

@[simp] theorem arithMC_step : arithMC.step = 0 := rfl
@[simp] theorem arithMC_cmp (a b : ℕ) : arithMC.cmp a b = 0 := rfl
@[simp] theorem arithMC_cons (a : ℕ) : arithMC.cons a = 0 := rfl
@[simp] theorem arithMC_lab (a : ℕ) : arithMC.lab a = 0 := rfl
@[simp] theorem arithMC_nadd (a b : ℕ) : arithMC.nadd a b = 0 := rfl
@[simp] theorem arithMC_nmul (a b : ℕ) : arithMC.nmul a b = 0 := rfl

theorem labelsM_arith : ∀ F : Formula ℚ, (labelsM arithMC F).snd = 0
  | leaf _ _ _ => rfl
  | const _ => rfl
  | add _ _ L R => by simp [labelsM, labelsM_arith L, labelsM_arith R, arithMC_step]
  | mul _ _ L R => by simp [labelsM, labelsM_arith L, labelsM_arith R, arithMC_step]

theorem uniqM_arith : ∀ acc js : List ℕ, (uniqM arithMC acc js).snd = 0
  | _, [] => rfl
  | acc, j :: js => by simp [uniqM, memCost, uniqM_arith _ js, arithMC_step]

theorem relabelM_arith (L : List ℕ) : ∀ F : Formula ℚ, (relabelM arithMC L F).snd = 0
  | leaf _ _ _ => by simp [relabelM, idxCost, memCost, arithMC_step]
  | const _ => rfl
  | add _ _ F₁ F₂ => by simp [relabelM, relabelM_arith L F₁, relabelM_arith L F₂, arithMC_step]
  | mul _ _ F₁ F₂ => by simp [relabelM, relabelM_arith L F₁, relabelM_arith L F₂, arithMC_step]

theorem readsM_arith (i : ℕ) : ∀ G : Formula ℚ, (readsM arithMC i G).snd = 0
  | leaf _ _ _ => rfl
  | const _ => rfl
  | add _ _ L R => by simp [readsM, readsM_arith i L, readsM_arith i R, arithMC_step]
  | mul _ _ L R => by simp [readsM, readsM_arith i L, readsM_arith i R, arithMC_step]

theorem kOfAux_arith (G : Formula ℚ) : ∀ (l : List ℕ) (m : ℕ), (kOfAux arithMC G l m).snd = 0
  | [], _ => rfl
  | i :: l, m => by simp [kOfAux, readsM_arith, kOfAux_arith G l, arithMC_step]

theorem kOfM_arith (G : Formula ℚ) (n : ℕ) : (kOfM arithMC G n).snd = 0 := kOfAux_arith G _ 0

theorem ptsM_arith (k : ℕ) : ∀ m b, (ptsM arithMC k m b).snd = 0
  | 0, _ => rfl
  | m + 1, 0 => by simp [ptsM, ptsM_arith k m 0, arithMC_step]
  | m + 1, b + 1 => by simp [ptsM, ptsM_arith k m (b + 1), ptsM_arith k m b, arithMC_step]

/-- **Kesir aritmetiği sayısı `O(s²H + s⁵)`.** Yalnız kesir toplama, çarpma ve sıfır sınaması
sayılır (`arithMC`); ön işlemede hiç kesir işlemi yoktur. -/
theorem pitM_arith_le (F : Formula ℚ) :
    (pitM arithMC F).snd ≤ 13 * (fsize F + 1) ^ 2 * HStd F + 24 * (fsize F + 1) ^ 5 := by
  have hn := nOf_le F
  have hpm := prepM_cost_le arithMC (BStd F) (MStd F) (LabStd F) (nOf F) 1
    (arithMC_bnd _ _ _ _) (kStd F) (bStd F) (fsize F) (GOf F) hn
    (by rw [GOf, fsize_relabel])
    (by
      rw [GOf, Wt_relabel, nLeaves_relabel]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (nLeaves_le_fsize F)))
    (std_vars F)
    (by
      have h1 : fsize F * fsize F * fsize F ≤ (fsize F + 1) ^ 3 := by
        have := Nat.pow_le_pow_left (show fsize F ≤ fsize F + 1 by omega) 3
        have e : fsize F ^ 3 = fsize F * fsize F * fsize F := by ring
        omega
      have h2 : fsize F * fsize F ≤ (fsize F + 1) ^ 2 := by
        have := Nat.pow_le_pow_left (show fsize F ≤ fsize F + 1 by omega) 2
        have e : fsize F ^ 2 = fsize F * fsize F := by ring
        omega
      have := Nat.mul_le_mul h1 (show kStd F ≤ kStd F + 1 by omega)
      unfold MStd
      omega)
    (GOf F) (List.replicate (nOf F) 0) [] 0 (mem_subs_self _) (by simp) (by simp)
    (fun j => by
      simp only [pt, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> simp) (by simp) (by rw [GOf, fsize_relabel]; omega)
  rw [GOf, fsize_relabel] at hpm
  have hzero : (pitM arithMC F).snd =
      (prepM arithMC (pts (kStd F) (nOf F) (bStd F)) (GOf F) (List.replicate (nOf F) 0)
        []).snd := by
    unfold pitM
    simp only [labelsM_arith, uniqM_arith, relabelM_arith, kOfM_arith, ptsM_arith,
      labelsM_fst, uniqM_fst, relabelM_fst, kOfM_fst, neffM_fst, ptsM_fst, replicateM_fst]
    simp [neffM, replicateM, arithMC, kStd, bStd, GOf, nOf]
  rw [hzero]
  refine le_trans hpm ?_
  unfold nodeB HStd
  set s := fsize F
  set H := (pts (kStd F) (nOf F) (bStd F)).length
  have e4 : (s + 1) ^ 4 * s ≤ (s + 1) ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have e2 : s * (s + 3) ≤ 4 * (s + 1) ^ 2 := by nlinarith
  have e1 : s * (11 * s + 2) ≤ 13 * (s + 1) ^ 2 := by nlinarith
  have e5 : 4 * (s + 1) ^ 2 ≤ 4 * (s + 1) ^ 5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  nlinarith

end Arith

section Poly

theorem mem_le_sum : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.sum
  | [], _, h => by simp at h
  | x :: l, a, h => by
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · have := mem_le_sum l a h
        simp
        omega

theorem size_add_le (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  rw [Nat.size_le]
  have h1 := Nat.lt_size_self a
  have h2 := Nat.lt_size_self b
  have h3 : 2 ^ Nat.size a ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ Nat.size b ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

theorem size_maxLab_le (F : Formula ℚ) : Nat.size (maxLab F) ≤ labBits F := by
  rw [Nat.size_le]
  have hj : ∀ j ∈ labels F, j < 2 ^ labBits F := by
    intro j hj
    have h1 : Nat.size j + 1 ≤ labBits F :=
      mem_le_sum _ _ (List.mem_map.mpr ⟨j, hj, rfl⟩)
    exact lt_of_lt_of_le (Nat.lt_size_self j) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := foldl_max_le id (2 ^ labBits F - 1) (labels F) 0 (Nat.zero_le _)
    (fun j h => by have := hj j h; simp only [id]; omega)
  have hp : 0 < 2 ^ labBits F := Nat.two_pow_pos _
  unfold maxLab
  omega

theorem kStd_le (F : Formula ℚ) (k₀ : ℕ) (hk : F.ReadK k₀) : kStd F ≤ k₀ := by
  apply kOf_le
  apply readK_relabel _ F k₀ hk
  intro j₁ h₁ j₂ h₂ e
  have m₁ : j₁ ∈ uniq [] (labels F) := (mem_uniq [] _ j₁).mpr (Or.inr (mem_labels.mpr h₁))
  have m₂ : j₂ ∈ uniq [] (labels F) := (mem_uniq [] _ j₂).mpr (Or.inr (mem_labels.mpr h₂))
  have l₁ := List.idxOf_lt_length_of_mem m₁
  have l₂ := List.idxOf_lt_length_of_mem m₂
  have e₁ := List.getElem_idxOf l₁
  have e₂ := List.getElem_idxOf l₂
  calc j₁ = (uniq [] (labels F))[(uniq [] (labels F)).idxOf j₁] := e₁.symm
    _ = (uniq [] (labels F))[(uniq [] (labels F)).idxOf j₂] := by simp only [e]
    _ = j₂ := e₂

/-- `Σ_{k' ≤ k₀} NK k'`: destek bütçesinin üst sınırı. -/
def E0 (k₀ : ℕ) : ℕ := ∑ k' ∈ Finset.range (k₀ + 1), NK k'

theorem bStd_le (F : Formula ℚ) (k₀ : ℕ) (hk : F.ReadK k₀) : bStd F ≤ E0 k₀ := by
  have h1 := neff_le (kStd F) (nOf F)
  have h2 : NK (kStd F) ≤ E0 k₀ :=
    Finset.single_le_sum (f := fun k' => NK k') (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by have := kStd_le F k₀ hk; omega))
  unfold bStd
  omega

/-- Sabit `k₀` için `totB` katsayısı. -/
def T0 (k₀ : ℕ) : ℕ :=
  2 + 4 + 2 + 3 + (2 * k₀ + 13) + 5 * (k₀ + 1) * (k₀ + 2) ^ E0 k₀ + 2 +
    13 * (k₀ + 1) ^ E0 k₀ + 20 + 4 + 1

theorem pow_le_Q {P a e : ℕ} (hP : 1 ≤ P) (h : a ≤ e) : P ^ a ≤ P ^ e := Nat.pow_le_pow_right hP h

theorem totB_le (k₀ s n k b H P : ℕ) (hP : s + 1 ≤ P) (hn : n ≤ s) (hk : k ≤ k₀)
    (hb : b ≤ E0 k₀) (hH : H ≤ ((k₀ + 1) * P) ^ E0 k₀) :
    totB s n k b H ≤ T0 k₀ * P ^ (E0 k₀ + 5) := by
  have hP1 : 1 ≤ P := by omega
  set E := E0 k₀ with hE
  set Q := P ^ (E + 5) with hQ
  have q1 : P ≤ Q := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ Q := pow_le_Q hP1 (by omega)
  have q2 : P ^ 2 ≤ Q := pow_le_Q hP1 (by omega)
  have q5 : P ^ 5 ≤ Q := pow_le_Q hP1 (by omega)
  have qE1 : P ^ (E + 1) ≤ Q := pow_le_Q hP1 (by omega)
  have qE2 : P ^ (E + 2) ≤ Q := pow_le_Q hP1 (by omega)
  have hPP : P * P = P ^ 2 := by ring
  -- terimler
  have t1 : s * (s + 2) ≤ 2 * P ^ 2 := by rw [← hPP]; nlinarith
  have t2 : s * (3 * s + 3) + 1 ≤ 4 * P ^ 2 := by rw [← hPP]; nlinarith
  have t3 : s * (2 * n + 2) ≤ 2 * P ^ 2 := by rw [← hPP]; nlinarith
  have t4 : n * (2 * s + 2) + 1 ≤ 3 * P ^ 2 := by rw [← hPP]; nlinarith
  have t5 : (k + 6) * (n + 1) * 2 + 1 ≤ (2 * k₀ + 13) * P := by nlinarith
  have hZ : (n + 1) * (k + 1) + 1 ≤ (k₀ + 2) * P := by nlinarith
  have t6 : 5 * (n + 1) * (k + 1) * ((n + 1) * (k + 1) + 1) ^ b ≤
      5 * (k₀ + 1) * (k₀ + 2) ^ E * P ^ (E + 1) := by
    have z1 : ((n + 1) * (k + 1) + 1) ^ b ≤ ((k₀ + 2) * P) ^ E :=
      le_trans (Nat.pow_le_pow_left hZ b) (Nat.pow_le_pow_right (by nlinarith) hb)
    have z2 : (n + 1) * (k + 1) ≤ (k₀ + 1) * P := by nlinarith
    calc 5 * (n + 1) * (k + 1) * ((n + 1) * (k + 1) + 1) ^ b
        = 5 * ((n + 1) * (k + 1)) * ((n + 1) * (k + 1) + 1) ^ b := by ring
      _ ≤ 5 * ((k₀ + 1) * P) * ((k₀ + 2) * P) ^ E :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ z2) z1
      _ = 5 * (k₀ + 1) * (k₀ + 2) ^ E * P ^ (E + 1) := by rw [mul_pow]; ring
  have t7 : 2 * n + 1 ≤ 2 * P := by omega
  have t8 : s * nodeB H s ≤ 13 * (k₀ + 1) ^ E * P ^ (E + 2) + 20 * P ^ 5 + 4 * P ^ 2 := by
    unfold nodeB
    have a1 : s * (H * (11 * s + 2)) ≤ 13 * (k₀ + 1) ^ E * P ^ (E + 2) := by
      have b1 : s * (11 * s + 2) ≤ 13 * P ^ 2 := by rw [← hPP]; nlinarith
      calc s * (H * (11 * s + 2)) = H * (s * (11 * s + 2)) := by ring
        _ ≤ ((k₀ + 1) * P) ^ E * (13 * P ^ 2) := Nat.mul_le_mul hH b1
        _ = 13 * (k₀ + 1) ^ E * P ^ (E + 2) := by rw [mul_pow]; ring
    have a2 : s * (20 * (s + 1) ^ 4) ≤ 20 * P ^ 5 := by
      have : (s + 1) ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left hP 4
      calc s * (20 * (s + 1) ^ 4) ≤ P * (20 * P ^ 4) := Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul_left _ this)
        _ = 20 * P ^ 5 := by ring
    have a3 : s * (s + 3) ≤ 4 * P ^ 2 := by rw [← hPP]; nlinarith
    have e : s * (H * (11 * s + 2) + 20 * (s + 1) ^ 4 + s + 3) =
        s * (H * (11 * s + 2)) + s * (20 * (s + 1) ^ 4) + s * (s + 3) := by ring
    rw [e]
    omega
  have hcoef : 1 ≤ (k₀ + 1) ^ E := Nat.one_le_pow _ _ (by omega)
  unfold totB T0
  have m1 : 5 * (k₀ + 1) * (k₀ + 2) ^ E * P ^ (E + 1) ≤ 5 * (k₀ + 1) * (k₀ + 2) ^ E * Q :=
    Nat.mul_le_mul_left _ qE1
  have m2 : 13 * (k₀ + 1) ^ E * P ^ (E + 2) ≤ 13 * (k₀ + 1) ^ E * Q := Nat.mul_le_mul_left _ qE2
  have m3 : (2 * k₀ + 13) * P ≤ (2 * k₀ + 13) * Q := Nat.mul_le_mul_left _ q1
  have m4 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem cStd_le (F : Formula ℚ) (k₀ : ℕ) (hk : F.ReadK k₀) :
    cStd F ≤ (12 * k₀ + 59) ^ 2 * (inSize F + 1) ^ 8 := by
  set P := inSize F + 1 with hP
  have hP1 : 1 ≤ P := by omega
  have hsP : fsize F + 1 ≤ P := by unfold inSize at hP; omega
  have hcP : coefBits F ≤ P := by unfold inSize at hP; omega
  have hlP : labBits F ≤ P := by unfold inSize at hP; omega
  have hk' := kStd_le F k₀ hk
  have hn := nOf_le F
  have hPP3 : P ^ 3 ≤ P ^ 4 := Nat.pow_le_pow_right hP1 (by norm_num)
  have hP4 : 1 ≤ P ^ 4 := Nat.one_le_pow _ _ hP1
  have hPle4 : P ≤ P ^ 4 := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 4 := Nat.pow_le_pow_right hP1 (by norm_num)
  have hM : MStd F ≤ (k₀ + 2) * P ^ 3 := by
    unfold MStd
    have a1 : (fsize F + 1) ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left hsP 3
    have a2 : (fsize F + 1) ^ 2 ≤ P ^ 3 :=
      le_trans (Nat.pow_le_pow_left hsP 2) (Nat.pow_le_pow_right hP1 (by norm_num))
    have a3 : (fsize F + 1) ^ 3 * (kStd F + 1) ≤ P ^ 3 * (k₀ + 1) :=
      Nat.mul_le_mul a1 (by omega)
    nlinarith
  have sB : Nat.size (BStd F) ≤ coefBits F + fsize F * (MStd F + 1) + 1 := by
    unfold BStd
    have h1 := size_mul_le (Wt F) ((MStd F + 1) ^ fsize F)
    have h2 := size_Wt_le F
    have h3 := size_pow_le (MStd F + 1) (fsize F)
    have h4 : fsize F * Nat.size (MStd F + 1) ≤ fsize F * (MStd F + 1) :=
      Nat.mul_le_mul_left _ (size_le_self _)
    omega
  have sL : Nat.size (LabStd F) ≤ labBits F + MStd F + 1 := by
    unfold LabStd
    have h1 := size_add_le (maxLab F) (MStd F)
    have h2 := size_maxLab_le F
    have h3 := size_le_self (MStd F)
    omega
  have sS : Nat.size (BStd F + MStd F + LabStd F) ≤ (3 * k₀ + 13) * P ^ 4 := by
    have h1 := size_add_le (BStd F + MStd F) (LabStd F)
    have h2 := size_add_le (BStd F) (MStd F)
    have h3 := size_le_self (MStd F)
    have h4 : fsize F * (MStd F + 1) ≤ P * ((k₀ + 2) * P ^ 3 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h5 : P * ((k₀ + 2) * P ^ 3 + 1) = (k₀ + 2) * P ^ 4 + P := by ring
    have h6 : (k₀ + 2) * P ^ 3 ≤ (k₀ + 2) * P ^ 4 := Nat.mul_le_mul_left _ hPP3
    nlinarith
  unfold cStd
  have hin : 4 * Nat.size (BStd F + MStd F + LabStd F) + nOf F + 6 ≤ (12 * k₀ + 59) * P ^ 4 := by
    nlinarith
  calc (4 * Nat.size (BStd F + MStd F + LabStd F) + nOf F + 6) ^ 2
      ≤ ((12 * k₀ + 59) * P ^ 4) ^ 2 := Nat.pow_le_pow_left hin 2
    _ = (12 * k₀ + 59) ^ 2 * P ^ 8 := by ring

/-- **Standart girdi boyunda polinom (sabit k).** -/
theorem pitM_std_poly (k₀ : ℕ) : ∃ C e : ℕ, ∀ F : Formula ℚ, F.ReadK k₀ →
    (pitM stdMC F).snd ≤ C * (inSize F + 1) ^ e := by
  refine ⟨(12 * k₀ + 59) ^ 2 * T0 k₀, 8 + (E0 k₀ + 5), fun F hk => ?_⟩
  set P := inSize F + 1 with hP
  have hsP : fsize F + 1 ≤ P := by unfold inSize at hP; omega
  have hn := nOf_le F
  have hk' := kStd_le F k₀ hk
  have hb := bStd_le F k₀ hk
  have hH : HStd F ≤ ((k₀ + 1) * P) ^ E0 k₀ := by
    unfold HStd
    refine le_trans (length_pts_le _ _ _) ?_
    refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul (show nOf F + 1 ≤ P by omega)
      (show kStd F + 1 ≤ k₀ + 1 by omega)) _) ?_
    rw [Nat.mul_comm P]
    exact Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hb
  have h1 := pitM_std_le F
  have h2 := totB_le k₀ (fsize F) (nOf F) (kStd F) (bStd F) (HStd F) P hsP hn hk' hb hH
  have h3 := cStd_le F k₀ hk
  calc (pitM stdMC F).snd ≤ cStd F * totB (fsize F) (nOf F) (kStd F) (bStd F) (HStd F) := h1
    _ ≤ ((12 * k₀ + 59) ^ 2 * P ^ 8) * (T0 k₀ * P ^ (E0 k₀ + 5)) := Nat.mul_le_mul h3 h2
    _ = (12 * k₀ + 59) ^ 2 * T0 k₀ * P ^ (8 + (E0 k₀ + 5)) := by ring

/-- **Read-5, standart model.** -/
theorem pitM_std_read5 :
    (∀ F : Formula ℚ, (pitM stdMC F).fst = true ↔ F.toPoly = 0) ∧
    ∃ C e : ℕ, ∀ F : Formula ℚ, F.ReadK 5 → (pitM stdMC F).snd ≤ C * (inSize F + 1) ^ e :=
  ⟨fun F => pitM_correct stdMC F, pitM_std_poly 5⟩

end Poly

end Formula

end NexusPit
