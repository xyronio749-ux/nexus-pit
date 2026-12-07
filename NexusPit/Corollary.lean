import NexusPit.RankObstruction
import NexusPit.Triangular

/-!
NEXUS-PIT — rank engelinin k bloklu üçgensel cebire uygulanması.

`A = ⨂[K] (_ : Fin k), upperTri K` (boyut 3^k) değerli, sabit katsayıları tersinir bir
ROABP'nin hesapladığı sıfırdan farklı ve bütün değişkenlerin çarpımına bölünen polinom
en çok `3^k − 1` değişken içerir. Read-5 için: m ≤ 242.

Not: indirgemede geri yönlü bloklar alt üçgensel matrislerle temsil edilir; alt üçgensel
cebir, takas matrisiyle eşlenik alınarak üst üçgensel cebire izomorftur. Bu izomorfizm
bu dosyada formelleştirilmedi.
-/

namespace NexusPit

theorem rank_obstruction_triangular (K : Type*) [Field K] (k m : ℕ)
    (N : ℕ → ℕ → PiTensorProduct K (fun _ : Fin k => upperTri K))
    (hN0 : ∀ l, IsUnit (N l 0))
    (ℓ : PiTensorProduct K (fun _ : Fin k => upperTri K) →ₗ[K] K)
    (F : MvPolynomial (Fin m) K)
    (hF : ∀ e : Fin m →₀ ℕ, F.coeff e =
      ℓ (ordProd (fun l => N l (if h : l < m then e ⟨l, h⟩ else 0)) m))
    (hdiv : (∏ i : Fin m, MvPolynomial.X i) ∣ F) (hF0 : F ≠ 0) :
    m + 1 ≤ 3 ^ k := by
  have h := rank_obstruction_mvPolynomial m N hN0 ℓ F hF hdiv hF0
  rwa [finrank_upperTri_piTensor] at h

/-- Read-5 özel hâli: en çok 242 değişken. -/
theorem rank_obstruction_read5 (K : Type*) [Field K] (m : ℕ)
    (N : ℕ → ℕ → PiTensorProduct K (fun _ : Fin 5 => upperTri K))
    (hN0 : ∀ l, IsUnit (N l 0))
    (ℓ : PiTensorProduct K (fun _ : Fin 5 => upperTri K) →ₗ[K] K)
    (F : MvPolynomial (Fin m) K)
    (hF : ∀ e : Fin m →₀ ℕ, F.coeff e =
      ℓ (ordProd (fun l => N l (if h : l < m then e ⟨l, h⟩ else 0)) m))
    (hdiv : (∏ i : Fin m, MvPolynomial.X i) ∣ F) (hF0 : F ≠ 0) :
    m ≤ 242 := by
  have h := rank_obstruction_triangular K 5 m N hN0 ℓ F hF hdiv hF0
  norm_num at h
  omega

end NexusPit
