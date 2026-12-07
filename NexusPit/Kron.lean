import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
NEXUS-PIT — NX-092 madde 10 (cebirsel çekirdek): yuva başına 2×2 matrislerin Kronecker çarpımı.

Yuva kümesi `σ` (sonlu). `T : σ → Matrix (Fin 2) (Fin 2) R` için
`piKron T (i, i') = ∏_s T s (i s) (i' s)`; bu, `⊗_s T s`'nin `(σ → Fin 2)` indeksli matrisidir.

* `piKron_mul` (karışık çarpım): `⊗ (A s · B s) = (⊗ A) · (⊗ B)`.
* `piKron_one`: birim yuvalar birim matris verir (madde 10.10: kullanılmayan bloklar 1).
* `piKron_list_prod`: her yuvada aynı sıralı listeyle çarpım ⇒ `⊗_s ∏_x Q s x = ∏_x ⊗_s Q s x`
  (madde 10.9: blokların ortak değişken sırasında birleşmesi).
* `piKron_transpose_mix` (madde 10.8): bazı yuvaları transpoz etmek, indeks çiftinin o
  yuvalardaki bileşenlerini takas etmektir.
-/

namespace NexusPit

open Matrix

section Kron

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Yuva başına 2×2 matrislerin Kronecker çarpımı. -/
def piKron (T : σ → Matrix (Fin 2) (Fin 2) R) : Matrix (σ → Fin 2) (σ → Fin 2) R :=
  Matrix.of fun i i' => ∏ s, T s (i s) (i' s)

omit [DecidableEq σ] in
theorem piKron_apply (T : σ → Matrix (Fin 2) (Fin 2) R) (i i' : σ → Fin 2) :
    piKron T i i' = ∏ s, T s (i s) (i' s) := rfl

/-- **Karışık çarpım.** -/
theorem piKron_mul (A B : σ → Matrix (Fin 2) (Fin 2) R) :
    piKron (fun s => A s * B s) = piKron A * piKron B := by
  ext i i'
  simp only [piKron_apply, Matrix.mul_apply]
  have h := Finset.prod_univ_sum (fun _ : σ => (Finset.univ : Finset (Fin 2)))
    (fun s m => A s (i s) m * B s m (i' s))
  simp only [Fintype.piFinset_univ] at h
  rw [h]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.prod_mul_distrib]

omit [DecidableEq σ] in
/-- **Birim yuvalar birim matris verir.** -/
theorem piKron_one :
    piKron (fun _ : σ => (1 : Matrix (Fin 2) (Fin 2) R)) = 1 := by
  ext i i'
  rw [piKron_apply, Matrix.one_apply]
  by_cases h : i = i'
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    obtain ⟨s, hs⟩ : ∃ s, i s ≠ i' s := by
      by_contra hc
      exact h (funext fun s => not_not.mp fun hne => hc ⟨s, hne⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

/-- **Ortak sıralı listeyle çarpım yuvalar arasında yer değiştirir.** -/
theorem piKron_list_prod {α : Type*} (Q : σ → α → Matrix (Fin 2) (Fin 2) R) :
    ∀ xs : List α, piKron (fun s => (xs.map (Q s)).prod) =
      (xs.map (fun x => piKron (fun s => Q s x))).prod
  | [] => by simpa using (piKron_one (R := R) (σ := σ))
  | x :: xs => by
      simp only [List.map_cons, List.prod_cons]
      rw [piKron_mul (fun s => Q s x) (fun s => (xs.map (Q s)).prod), piKron_list_prod Q xs]

/-- `bwd` yuvalarında iki indeksin bileşenlerini takas eder. -/
def mixIdx (bwd : σ → Bool) (i i' : σ → Fin 2) : σ → Fin 2 :=
  fun s => if bwd s then i' s else i s

omit [DecidableEq σ] in
/-- **Transpoz hizalama.** `bwd` yuvalarını transpoz etmek, indekslerin o yuvalardaki
bileşenlerini takas etmektir. -/
theorem piKron_transpose_mix (bwd : σ → Bool) (B : σ → Matrix (Fin 2) (Fin 2) R)
    (i i' : σ → Fin 2) :
    piKron B i i' =
      piKron (fun s => if bwd s then (B s)ᵀ else B s) (mixIdx bwd i i') (mixIdx bwd i' i) := by
  simp only [piKron_apply, mixIdx]
  refine Finset.prod_congr rfl (fun s _ => ?_)
  by_cases h : bwd s <;> simp [h]

end Kron

end NexusPit
