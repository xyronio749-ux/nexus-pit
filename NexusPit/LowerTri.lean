import NexusPit.Triangular
import NexusPit.Expansion
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
NEXUS-PIT — NX-086, madde 5'in kalanı: alt üçgensel blok cebirleri.

İndirgemede geri yönlü bir blok `Π_{i azalan} Φ_i` devrik alınarak `Π_{i artan} Φ_iᵀ`
yazılır; üst üçgensel matrislerin devrikleri alt üçgenseldir (`mem_upperTri_iff_transpose`).
Bu dosya:

* `lowerTri K` alt cebirini tanımlar;
* takas permütasyonuyla eşlenik alma `M ↦ P M P⁻¹` (P = [[0,1],[1,0]]) üzerinden
  `upperTri K ≃ₐ[K] lowerTri K` cebir izomorfizmini kurar;
* yönleri karışık blokların (`triBlock K b`) k-katlı tensör çarpımının boyutunun 3^k
  olduğunu ve rank engelinin bu cebirde de `m + 1 ≤ 3^k` verdiğini gösterir.
-/

namespace NexusPit

variable (K : Type*) [Field K]

/-- Alt üçgensel 2×2 matrisler: `M 0 1 = 0`. -/
def lowerTri : Subalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 0 1 = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  algebraMap_mem' := by
    intro r
    simp [Algebra.algebraMap_eq_smul_one]

/-- Üst üçgensel bir matrisin devriği alt üçgenseldir (ve tersi). -/
theorem mem_upperTri_iff_transpose (M : Matrix (Fin 2) (Fin 2) K) :
    M ∈ upperTri K ↔ M.transpose ∈ lowerTri K :=
  Iff.rfl

/-- `0 ↔ 1` takası. -/
abbrev swap01 : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

/-- Takas matrisiyle eşlenik alma: satır ve sütunları `0 ↔ 1` ile yeniden indeksler. -/
noncomputable def swapAlgEquiv : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] Matrix (Fin 2) (Fin 2) K :=
  Matrix.reindexAlgEquiv K K swap01

theorem swapAlgEquiv_apply (M : Matrix (Fin 2) (Fin 2) K) (i j : Fin 2) :
    swapAlgEquiv K M i j = M (swap01 i) (swap01 j) := by
  simp [swapAlgEquiv]

theorem swapAlgEquiv_symm_apply (M : Matrix (Fin 2) (Fin 2) K) (i j : Fin 2) :
    (swapAlgEquiv K).symm M i j = M (swap01 i) (swap01 j) := by
  simp [swapAlgEquiv]

/-- Takas eşleniği üst üçgensel cebiri tam olarak alt üçgensel cebire götürür. -/
theorem map_upperTri :
    (upperTri K).map (swapAlgEquiv K : Matrix (Fin 2) (Fin 2) K →ₐ[K] Matrix (Fin 2) (Fin 2) K) =
      lowerTri K := by
  ext M
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (swapAlgEquiv K x) 0 1 = 0
    rw [swapAlgEquiv_apply]
    exact hx
  · intro hM
    refine ⟨(swapAlgEquiv K).symm M, ?_, ?_⟩
    · change ((swapAlgEquiv K).symm M) 1 0 = 0
      rw [swapAlgEquiv_symm_apply]
      exact hM
    · exact (swapAlgEquiv K).apply_symm_apply M

/-- **Üst üçgensel ≅ alt üçgensel** (K-cebir izomorfizmi). -/
noncomputable def upperLowerEquiv : upperTri K ≃ₐ[K] lowerTri K :=
  ((swapAlgEquiv K).subalgebraMap (upperTri K)).trans
    (Subalgebra.equivOfEq _ _ (map_upperTri K))

theorem finrank_lowerTri : Module.finrank K (lowerTri K) = 3 := by
  rw [← (upperLowerEquiv K).toLinearEquiv.finrank_eq, finrank_upperTri]

/-- Yönü `b` olan blok cebiri: `true` ileri (üst üçgensel), `false` geri (alt üçgensel). -/
def triBlock : Bool → Subalgebra K (Matrix (Fin 2) (Fin 2) K)
  | true => upperTri K
  | false => lowerTri K

theorem finrank_triBlock (b : Bool) : Module.finrank K (triBlock K b) = 3 := by
  cases b
  · exact finrank_lowerTri K
  · exact finrank_upperTri K

/-- Her blok cebiri, yönünden bağımsız olarak üst üçgensel cebire izomorftur. -/
noncomputable def triBlockEquiv : (b : Bool) → triBlock K b ≃ₐ[K] upperTri K
  | true => AlgEquiv.refl
  | false => (upperLowerEquiv K).symm

/-- **Yönleri karışık k bloğun tensör çarpımının boyutu 3^k'dir.** -/
theorem finrank_triBlock_piTensor (k : ℕ) (dir : Fin k → Bool) :
    Module.finrank K (PiTensorProduct K (fun i => triBlock K (dir i))) = 3 ^ k := by
  let b : ∀ i, Module.Basis (Fin 3) K (triBlock K (dir i)) := fun i =>
    Module.finBasisOfFinrankEq K (triBlock K (dir i)) (finrank_triBlock K (dir i))
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct b)]
  simp

/-- **Rank engeli, yönleri karışık bloklarla.** İleri bloklar üst, geri bloklar alt
üçgensel olsun; ROABP'nin hesapladığı polinom sıfırdan farklı ve `x_0 ⋯ x_{m-1}`'e
bölünüyorsa `m + 1 ≤ 3^k`. -/
theorem rank_obstruction_roabp_mixed (k m D : ℕ) (dir : Fin k → Bool)
    (N : ℕ → ℕ → PiTensorProduct K (fun i => triBlock K (dir i)))
    (hD : ∀ l d, D ≤ d → N l d = 0) (hN0 : ∀ l, IsUnit (N l 0))
    (ℓ : PiTensorProduct K (fun i => triBlock K (dir i)) →ₗ[K] K)
    (hdiv : (∏ i ∈ Finset.range m, MvPolynomial.X i) ∣ roabpPoly ℓ N D m)
    (hF0 : roabpPoly ℓ N D m ≠ 0) :
    m + 1 ≤ 3 ^ k := by
  have h := rank_obstruction_roabp m D N hD hN0 ℓ hdiv hF0
  rwa [finrank_triBlock_piTensor] at h

end NexusPit
