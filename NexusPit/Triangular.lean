import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.RingTheory.PiTensorProduct

/-!
NEXUS-PIT — NX-086, Aşama 2, madde 4–5 (kısmi).

Üst üçgensel 2×2 matrisler bir alt cebirdir ve boyutu 3'tür. İki sonlu boyutlu cebirin
tensör çarpımının boyutu çarpımdır (Mathlib `Module.finrank_tensorProduct`). k-katlı
tensör çarpımının boyutu 3^k'dir (`Basis.piTensorProduct` ile).
-/

namespace NexusPit

variable (K : Type*) [Field K]

/-- Üst üçgensel 2×2 matrisler: `M 1 0 = 0`. -/
def upperTri : Subalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 1 0 = 0}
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

/-- `M ↦ M 1 0` doğrusal fonksiyoneli. -/
def entry10 : Matrix (Fin 2) (Fin 2) K →ₗ[K] K where
  toFun M := M 1 0
  map_add' M N := by simp
  map_smul' c M := by simp

theorem upperTri_toSubmodule :
    Subalgebra.toSubmodule (upperTri K) = LinearMap.ker (entry10 K) := by
  ext M
  exact Iff.rfl

theorem entry10_surjective : Function.Surjective (entry10 K) := by
  intro c
  refine ⟨Matrix.of ![![0, 0], ![c, 0]], ?_⟩
  change Matrix.of ![![0, 0], ![c, 0]] 1 0 = c
  simp

/-- **Üçgensel cebirin boyutu 3'tür.** -/
theorem finrank_upperTri : Module.finrank K (upperTri K) = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (entry10 K)
  rw [LinearMap.range_eq_top.mpr (entry10_surjective K), finrank_top, Module.finrank_self,
    ← upperTri_toSubmodule, Subalgebra.finrank_toSubmodule, Module.finrank_matrix,
    Module.finrank_self] at h
  simp at h
  omega

instance : Module.Finite K (upperTri K) := by
  apply Module.finite_of_finrank_pos
  rw [finrank_upperTri]
  norm_num

/-- İki bloğun tensör çarpımı: boyut 3 · 3 = 9. -/
theorem finrank_upperTri_tensor :
    Module.finrank K (TensorProduct K (upperTri K) (upperTri K)) = 9 := by
  rw [Module.finrank_tensorProduct, finrank_upperTri]

/-- **k blokluk cebirin boyutu 3^k'dir.** `⨂[K] (_ : Fin k), upperTri K`. -/
theorem finrank_upperTri_piTensor (k : ℕ) :
    Module.finrank K (PiTensorProduct K (fun _ : Fin k => upperTri K)) = 3 ^ k := by
  let b : Module.Basis (Fin 3) K (upperTri K) :=
    Module.finBasisOfFinrankEq K (upperTri K) (finrank_upperTri K)
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct (fun _ : Fin k => b))]
  simp

end NexusPit
