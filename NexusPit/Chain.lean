import NexusPit.Leaves
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
NEXUS-PIT — NX-086 madde 10a: omurga zincirinin terslenebilir matris temsili.

Omurga üzerindeki bir düğüm `v = α(q ∘ s) + β` (q: yoldaki çocuk, s: yan alt ağaç) afin bir
dönüşümdür; `(q, 1)ᵀ ↦ M_v (q, 1)ᵀ`:
* toplama: `M_v = [[α, α s + β], [0, 1]]`,
* çarpma:  `M_v = [[α s, β], [0, 1]]`.

* `spineMat F q`: `q` yolu boyunca düğüm matrislerinin çarpımı.
* `spineMat_mulVec`: `spineMat F q · (p_G, 1)ᵀ = (p_F, 1)ᵀ` (`G = F.subAt q`).
* `spineMat_append`: yol bölünürse çarpım bölünür (parçalar).
* `spineMat_bottom`: alt satır `(0, 1)`; matris üst üçgensel ve `(2,2)` girdisi 1.
* `isUnit_spineMat_zero`: NX hipotezi ve `α_v ≠ 0` ile matris 0'da terslenebilir.
* `spineGates`, `spineGates_spec`: her düğüm matrisi yalnız kendi yan alt ağacının polinomuna
  bağlıdır.
-/

namespace NexusPit

namespace Formula

open MvPolynomial

section Chain

variable {K : Type*} [Field K]

/-- Toplama düğümünün matrisi: `q ↦ α (q + s) + β`. -/
noncomputable def addMat (α β : K) (s : MvPolynomial ℕ K) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K) :=
  !![C α, C α * s + C β; 0, 1]

/-- Çarpma düğümünün matrisi: `q ↦ α (q · s) + β`. -/
noncomputable def mulMat (α β : K) (s : MvPolynomial ℕ K) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K) :=
  !![C α * s, C β; 0, 1]

/-- NX biçim koşulu: yapraklarda `a ≠ 0`, kapılarda `α ≠ 0`. -/
def WellFormed : Formula K → Prop
  | leaf _ a _ => a ≠ 0
  | const _ => True
  | add α _ L R => α ≠ 0 ∧ L.WellFormed ∧ R.WellFormed
  | mul α _ L R => α ≠ 0 ∧ L.WellFormed ∧ R.WellFormed

/-- `q` yolu boyunca düğümler: (yan alt ağacın konumu, düğüm matrisi). -/
noncomputable def spineGates :
    Formula K → List Bool → List (List Bool × Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K))
  | add α β L R, b :: q =>
      if b then ([false], addMat α β L.toPoly) ::
          (R.spineGates q).map (fun u => (true :: u.1, u.2))
        else ([true], addMat α β R.toPoly) ::
          (L.spineGates q).map (fun u => (false :: u.1, u.2))
  | mul α β L R, b :: q =>
      if b then ([false], mulMat α β L.toPoly) ::
          (R.spineGates q).map (fun u => (true :: u.1, u.2))
        else ([true], mulMat α β R.toPoly) ::
          (L.spineGates q).map (fun u => (false :: u.1, u.2))
  | _, _ => []

/-- Omurga matrisi: düğüm matrislerinin yol sırasıyla çarpımı. -/
noncomputable def spineMat (F : Formula K) (q : List Bool) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K) :=
  ((F.spineGates q).map Prod.snd).prod

theorem spineGates_nil (F : Formula K) : F.spineGates [] = [] := by
  cases F <;> rfl

theorem spineMat_nil (F : Formula K) : F.spineMat [] = 1 := by
  simp [spineMat, spineGates_nil]

theorem spineMat_add_true (α β : K) (L R : Formula K) (q : List Bool) :
    (add α β L R).spineMat (true :: q) = addMat α β L.toPoly * R.spineMat q := by
  simp [spineMat, spineGates, Function.comp_def]

theorem spineMat_add_false (α β : K) (L R : Formula K) (q : List Bool) :
    (add α β L R).spineMat (false :: q) = addMat α β R.toPoly * L.spineMat q := by
  simp [spineMat, spineGates, Function.comp_def]

theorem spineMat_mul_true (α β : K) (L R : Formula K) (q : List Bool) :
    (mul α β L R).spineMat (true :: q) = mulMat α β L.toPoly * R.spineMat q := by
  simp [spineMat, spineGates, Function.comp_def]

theorem spineMat_mul_false (α β : K) (L R : Formula K) (q : List Bool) :
    (mul α β L R).spineMat (false :: q) = mulMat α β R.toPoly * L.spineMat q := by
  simp [spineMat, spineGates, Function.comp_def]

/-- **Zincir temsili.** `q` yolunun ucundaki alt formül `G` ise
`spineMat F q · (p_G, 1)ᵀ = (p_F, 1)ᵀ`. -/
theorem spineMat_mulVec : ∀ (q : List Bool) (F G : Formula K), F.subAt q = some G →
    (F.spineMat q).mulVec ![G.toPoly, 1] = ![F.toPoly, 1]
  | [], F, G, h => by
      simp only [subAt, Option.some.injEq] at h
      subst h
      rw [spineMat_nil, Matrix.one_mulVec]
  | b :: q, F, G, h => by
      cases F with
      | leaf k a b' => simp [subAt] at h
      | const c => simp [subAt] at h
      | add α β L R =>
        cases b
        · simp only [subAt, Bool.false_eq_true, ite_false] at h
          rw [spineMat_add_false, ← Matrix.mulVec_mulVec, spineMat_mulVec q L G h]
          funext i
          fin_cases i <;> simp [addMat, toPoly, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
        · simp only [subAt, ite_true] at h
          rw [spineMat_add_true, ← Matrix.mulVec_mulVec, spineMat_mulVec q R G h]
          funext i
          fin_cases i <;> simp [addMat, toPoly, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
      | mul α β L R =>
        cases b
        · simp only [subAt, Bool.false_eq_true, ite_false] at h
          rw [spineMat_mul_false, ← Matrix.mulVec_mulVec, spineMat_mulVec q L G h]
          funext i
          fin_cases i <;> simp [mulMat, toPoly, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
        · simp only [subAt, ite_true] at h
          rw [spineMat_mul_true, ← Matrix.mulVec_mulVec, spineMat_mulVec q R G h]
          funext i
          fin_cases i <;> simp [mulMat, toPoly, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring

/-- **Zincir temsili, skaler biçim.** `p_F = (spineMat F q)₀₀ · p_G + (spineMat F q)₀₁`. -/
theorem toPoly_eq_spine (q : List Bool) (F G : Formula K) (h : F.subAt q = some G) :
    F.toPoly = F.spineMat q 0 0 * G.toPoly + F.spineMat q 0 1 := by
  have e := congrFun (spineMat_mulVec q F G h) 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e
  exact e.symm

/-- **Yol bölünürse omurga matrisi çarpım olarak bölünür** (parçalar). -/
theorem spineMat_append : ∀ (q₁ q₂ : List Bool) (F G : Formula K), F.subAt q₁ = some G →
    F.spineMat (q₁ ++ q₂) = F.spineMat q₁ * G.spineMat q₂
  | [], q₂, F, G, h => by
      simp only [subAt, Option.some.injEq] at h
      subst h
      rw [List.nil_append, spineMat_nil, Matrix.one_mul]
  | b :: q₁, q₂, F, G, h => by
      cases F with
      | leaf k a b' => simp [subAt] at h
      | const c => simp [subAt] at h
      | add α β L R =>
        cases b
        · simp only [subAt, Bool.false_eq_true, ite_false] at h
          rw [List.cons_append, spineMat_add_false, spineMat_add_false,
            spineMat_append q₁ q₂ L G h, Matrix.mul_assoc]
        · simp only [subAt, ite_true] at h
          rw [List.cons_append, spineMat_add_true, spineMat_add_true,
            spineMat_append q₁ q₂ R G h, Matrix.mul_assoc]
      | mul α β L R =>
        cases b
        · simp only [subAt, Bool.false_eq_true, ite_false] at h
          rw [List.cons_append, spineMat_mul_false, spineMat_mul_false,
            spineMat_append q₁ q₂ L G h, Matrix.mul_assoc]
        · simp only [subAt, ite_true] at h
          rw [List.cons_append, spineMat_mul_true, spineMat_mul_true,
            spineMat_append q₁ q₂ R G h, Matrix.mul_assoc]

/-- Alt satırı `(0, 1)` olan iki matrisin çarpımının alt satırı `(0, 1)`'dir. -/
theorem bottom_mul {R : Type*} [CommRing R] (M N : Matrix (Fin 2) (Fin 2) R)
    (hM : M 1 0 = 0 ∧ M 1 1 = 1) (hN : N 1 0 = 0 ∧ N 1 1 = 1) :
    (M * N) 1 0 = 0 ∧ (M * N) 1 1 = 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2, hN.1, hN.2]

/-- **Omurga matrisi üst üçgenseldir, `(2,2)` girdisi 1.** -/
theorem spineMat_bottom : ∀ (q : List Bool) (F : Formula K),
    F.spineMat q 1 0 = 0 ∧ F.spineMat q 1 1 = 1
  | [], F => by simp [spineMat_nil]
  | b :: q, F => by
      cases F with
      | leaf k a b' => simp [spineMat, spineGates]
      | const c => simp [spineMat, spineGates]
      | add α β L R =>
        cases b
        · rw [spineMat_add_false]
          exact bottom_mul _ _ (by simp [addMat]) (spineMat_bottom q L)
        · rw [spineMat_add_true]
          exact bottom_mul _ _ (by simp [addMat]) (spineMat_bottom q R)
      | mul α β L R =>
        cases b
        · rw [spineMat_mul_false]
          exact bottom_mul _ _ (by simp [mulMat]) (spineMat_bottom q L)
        · rw [spineMat_mul_true]
          exact bottom_mul _ _ (by simp [mulMat]) (spineMat_bottom q R)

omit [Field K] in
theorem properSubs_subset_subs (F : Formula K) : F.properSubs ⊆ F.subs := by
  cases F <;> simp [properSubs, subs]

theorem NonzeroAtZero.left_add {α β : K} {L R : Formula K}
    (h : (add α β L R).NonzeroAtZero) : L.NonzeroAtZero := fun G hG =>
  h G (by simp only [properSubs, List.mem_append]; exact Or.inl (properSubs_subset_subs L hG))

theorem NonzeroAtZero.right_add {α β : K} {L R : Formula K}
    (h : (add α β L R).NonzeroAtZero) : R.NonzeroAtZero := fun G hG =>
  h G (by simp only [properSubs, List.mem_append]; exact Or.inr (properSubs_subset_subs R hG))

theorem NonzeroAtZero.left_mul {α β : K} {L R : Formula K}
    (h : (mul α β L R).NonzeroAtZero) : L.NonzeroAtZero := fun G hG =>
  h G (by simp only [properSubs, List.mem_append]; exact Or.inl (properSubs_subset_subs L hG))

theorem NonzeroAtZero.right_mul {α β : K} {L R : Formula K}
    (h : (mul α β L R).NonzeroAtZero) : R.NonzeroAtZero := fun G hG =>
  h G (by simp only [properSubs, List.mem_append]; exact Or.inr (properSubs_subset_subs R hG))

theorem constantCoeff_mul00 {R : Type*} [CommRing R] (M N : Matrix (Fin 2) (Fin 2) R)
    (hN : N 1 0 = 0) : (M * N) 0 0 = M 0 0 * N 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hN]

/-- **Köşegen 0'da sıfır değil.** NX hipotezi (yan alt ağaçlar 0'da sıfır değil) ve
`α_v ≠ 0` ile omurga matrisinin `(1,1)` girdisinin sabit terimi sıfırdan farklıdır. -/
theorem constantCoeff_spineMat_00 : ∀ (q : List Bool) (F : Formula K),
    F.NonzeroAtZero → F.WellFormed → constantCoeff (F.spineMat q 0 0) ≠ 0
  | [], F, _, _ => by simp [spineMat_nil]
  | b :: q, F, hH, hW => by
      cases F with
      | leaf k a b' => simp [spineMat, spineGates]
      | const c => simp [spineMat, spineGates]
      | add α β L R =>
        obtain ⟨hα, hWL, hWR⟩ := hW
        cases b
        · rw [spineMat_add_false, constantCoeff_mul00 _ _ (spineMat_bottom q L).1, map_mul]
          refine mul_ne_zero (by simp [addMat, hα]) ?_
          exact constantCoeff_spineMat_00 q L hH.left_add hWL
        · rw [spineMat_add_true, constantCoeff_mul00 _ _ (spineMat_bottom q R).1, map_mul]
          refine mul_ne_zero (by simp [addMat, hα]) ?_
          exact constantCoeff_spineMat_00 q R hH.right_add hWR
      | mul α β L R =>
        obtain ⟨hα, hWL, hWR⟩ := hW
        cases b
        · rw [spineMat_mul_false, constantCoeff_mul00 _ _ (spineMat_bottom q L).1, map_mul]
          refine mul_ne_zero ?_ (constantCoeff_spineMat_00 q L hH.left_mul hWL)
          have hs : constantCoeff R.toPoly ≠ 0 :=
            hH R (by simp only [properSubs, List.mem_append]; exact Or.inr (mem_subs_self R))
          simp [mulMat, hα, hs]
        · rw [spineMat_mul_true, constantCoeff_mul00 _ _ (spineMat_bottom q R).1, map_mul]
          refine mul_ne_zero ?_ (constantCoeff_spineMat_00 q R hH.right_mul hWR)
          have hs : constantCoeff L.toPoly ≠ 0 :=
            hH L (by simp only [properSubs, List.mem_append]; exact Or.inl (mem_subs_self L))
          simp [mulMat, hα, hs]

/-- **Omurga matrisi 0'da terslenebilirdir.** -/
theorem isUnit_spineMat_zero (q : List Bool) (F : Formula K) (hH : F.NonzeroAtZero)
    (hW : F.WellFormed) : IsUnit ((F.spineMat q).map constantCoeff) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, isUnit_iff_ne_zero]
  have hb := spineMat_bottom q F
  simp only [Matrix.map_apply, hb.1, hb.2, map_zero, map_one, mul_one, mul_zero, sub_zero]
  exact constantCoeff_spineMat_00 q F hH hW

/-- **Her düğüm matrisi yalnız kendi yan alt ağacına bağlıdır.** `spineGates F q`'nun her
`(s, M)` öğesi için `s = c ++ [!b]` ve `c ++ [b]` yolun öneki (`s` yan konum), `s`'de bir `G`
alt formülü var ve `M`, `G`'nin polinomundan kurulan bir toplama ya da çarpma matrisidir. -/
theorem spineGates_spec : ∀ (q : List Bool) (F : Formula K),
    ∀ u ∈ F.spineGates q, ∃ c b, u.1 = c ++ [!b] ∧ c ++ [b] <+: q ∧ ∃ G, F.subAt u.1 = some G ∧
      ∃ α β, u.2 = addMat α β G.toPoly ∨ u.2 = mulMat α β G.toPoly
  | [], F => by simp [spineGates_nil]
  | b :: q, F => by
      intro u hu
      cases F with
      | leaf k a b' => simp [spineGates] at hu
      | const c => simp [spineGates] at hu
      | add α β L R =>
        cases b
        · simp only [spineGates, Bool.false_eq_true, ite_false, List.mem_cons, List.mem_map]
            at hu
          rcases hu with rfl | ⟨w, hw, rfl⟩
          · exact ⟨[], false, rfl, by simp, R, by simp [subAt], α, β, Or.inl rfl⟩
          · obtain ⟨c, b', hc, hpre, G, hG, α', β', hM⟩ := spineGates_spec q L w hw
            refine ⟨false :: c, b', by simp [hc], by simpa using hpre, G, ?_, α', β', hM⟩
            simpa [subAt] using hG
        · simp only [spineGates, ite_true, List.mem_cons, List.mem_map] at hu
          rcases hu with rfl | ⟨w, hw, rfl⟩
          · exact ⟨[], true, rfl, by simp, L, by simp [subAt], α, β, Or.inl rfl⟩
          · obtain ⟨c, b', hc, hpre, G, hG, α', β', hM⟩ := spineGates_spec q R w hw
            refine ⟨true :: c, b', by simp [hc], by simpa using hpre, G, ?_, α', β', hM⟩
            simpa [subAt] using hG
      | mul α β L R =>
        cases b
        · simp only [spineGates, Bool.false_eq_true, ite_false, List.mem_cons, List.mem_map]
            at hu
          rcases hu with rfl | ⟨w, hw, rfl⟩
          · exact ⟨[], false, rfl, by simp, R, by simp [subAt], α, β, Or.inr rfl⟩
          · obtain ⟨c, b', hc, hpre, G, hG, α', β', hM⟩ := spineGates_spec q L w hw
            refine ⟨false :: c, b', by simp [hc], by simpa using hpre, G, ?_, α', β', hM⟩
            simpa [subAt] using hG
        · simp only [spineGates, ite_true, List.mem_cons, List.mem_map] at hu
          rcases hu with rfl | ⟨w, hw, rfl⟩
          · exact ⟨[], true, rfl, by simp, L, by simp [subAt], α, β, Or.inr rfl⟩
          · obtain ⟨c, b', hc, hpre, G, hG, α', β', hM⟩ := spineGates_spec q R w hw
            refine ⟨true :: c, b', by simp [hc], by simpa using hpre, G, ?_, α', β', hM⟩
            simpa [subAt] using hG

end Chain

end Formula

end NexusPit
