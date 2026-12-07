import NexusPit.Expansion
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
NEXUS-PIT — NX-092 madde 10.12 köprüsü: polinom matrisleriyle verilen ROABP için rank engeli.

* `matPolyHom`: `AddMonoidAlgebra (Matrix ι ι K) (ℕ →₀ ℕ) →+* Matrix ι ι (MvPolynomial ℕ K)`,
  `single e M ↦ (M i j · x^e)_{i,j}` (`liftNCRingHom`; değişkenler skaler, merkezî).
* `coeff_matPolyHom`: `(matPolyHom x i j)` polinomunun `e` katsayısı `(x.coeff e) i j`.
* `eq_sum_univariate`: değişkenleri `{l}` içinde ve `x_l`-derecesi `< D` olan polinomun açılımı.
* `rank_obstruction_matPoly`: `p = Σ_q c_q · (𝒩_0 ⋯ 𝒩_{m-1}) (g₁ q) (g₂ q)`, `𝒩_l`'nin girdileri
  yalnız `x_l`'ye bağlı, `𝒩_l(0)` terslenebilir, `p ≠ 0`, `x_0 ⋯ x_{m-1} ∣ p` ise
  `m + 1 ≤ |ι|²`.
-/

namespace NexusPit

open MvPolynomial

theorem ordProd_eq_list_prod {A : Type*} [Ring A] (f : ℕ → A) :
    ∀ n, ordProd f n = ((List.range n).map f).prod
  | 0 => by simp
  | n + 1 => by
      rw [ordProd, ordProd_eq_list_prod f n, List.range_succ, List.map_append, List.prod_append]
      simp

section Bridge

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matris katsayılı polinomdan polinom matrisine halka homomorfizması. -/
noncomputable def matPolyHom :
    AddMonoidAlgebra (Matrix ι ι K) (ℕ →₀ ℕ) →+* Matrix ι ι (MvPolynomial ℕ K) :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.mapMatrix (C : K →+* MvPolynomial ℕ K))
    ((Matrix.scalar ι : MvPolynomial ℕ K →+* Matrix ι ι (MvPolynomial ℕ K)).toMonoidHom.comp
      (monomialOneHom K ℕ))
    (fun _ _ => (Matrix.scalar_commute _ (fun r' => Commute.all _ r') _).symm)

theorem matPolyHom_single_apply (e : ℕ →₀ ℕ) (M : Matrix ι ι K) (i j : ι) :
    matPolyHom (AddMonoidAlgebra.single e M) i j = monomial e (M i j) := by
  simp only [matPolyHom, AddMonoidAlgebra.liftNCRingHom_single,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_ofClass, Function.comp_apply,
    Matrix.scalar_apply, Matrix.mul_diagonal, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [show monomialOneHom K ℕ (Multiplicative.ofAdd e) = monomial e 1 from rfl, C_mul_monomial,
    mul_one]

/-- **Katsayı uyumu.** -/
theorem coeff_matPolyHom (x : AddMonoidAlgebra (Matrix ι ι K) (ℕ →₀ ℕ)) (i j : ι)
    (e : ℕ →₀ ℕ) : (matPolyHom x i j).coeff e = (x.coeff e) i j := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Matrix.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
  | single m r =>
    rw [matPolyHom_single_apply, coeff_monomial, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs <;> simp

/-- **Tek değişkenli açılım.** -/
theorem eq_sum_univariate (p : MvPolynomial ℕ K) (l D : ℕ) (hv : p.vars ⊆ {l})
    (hd : p.degreeOf l < D) :
    p = ∑ d ∈ Finset.range D, monomial (Finsupp.single l d) (p.coeff (Finsupp.single l d)) := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [coeff_sum]
  simp only [coeff_monomial]
  have hzero : e ∉ p.support → p.coeff e = 0 := fun h => by
    simpa [MvPolynomial.mem_support_iff] using h
  by_cases he : e = Finsupp.single l (e l)
  · have hiff : ∀ d, Finsupp.single l d = e ↔ d = e l := by
      intro d
      constructor
      · intro h
        rw [← h]
        simp
      · intro h
        rw [h, ← he]
    by_cases hlt : e l < D
    · rw [Finset.sum_eq_single (e l)]
      · have h1 : Finsupp.single l (e l) = e := (hiff _).mpr rfl
        simp only [h1, ↓reduceIte]
      · intro d _ hne
        have h1 : ¬ Finsupp.single l d = e := fun h => hne ((hiff d).mp h)
        simp only [h1, ↓reduceIte]
      · intro h
        exact absurd (Finset.mem_range.mpr hlt) h
    · rw [Finset.sum_eq_zero]
      · apply hzero
        intro hm
        have := monomial_le_degreeOf l hm
        omega
      · intro d hdD
        rw [ite_eq_right_iff]
        intro h
        exfalso
        have := (hiff d).mp h
        rw [Finset.mem_range] at hdD
        omega
  · obtain ⟨x, hxl, hex⟩ : ∃ x, x ≠ l ∧ e x ≠ 0 := by
      by_contra hc
      apply he
      ext x
      by_cases hxl : x = l
      · subst hxl
        simp
      · have : e x = 0 := by
          by_contra hne
          exact hc ⟨x, hxl, hne⟩
        simp [this, Ne.symm hxl]
    rw [Finset.sum_eq_zero]
    · apply hzero
      intro hm
      have hxv : x ∈ p.vars :=
        (mem_vars_iff_mem_support x).mpr ⟨e, hm, Finsupp.mem_support_iff.mpr hex⟩
      exact hxl (Finset.mem_singleton.mp (hv hxv))
    · intro d _
      rw [ite_eq_right_iff]
      intro h
      exfalso
      apply hex
      rw [← h]
      simp [Ne.symm hxl]

/-- **Polinom matrisleriyle verilen ROABP için rank engeli.** -/
theorem rank_obstruction_matPoly (m : ℕ) (𝒩 : ℕ → Matrix ι ι (MvPolynomial ℕ K))
    (hvars : ∀ l < m, ∀ i j, (𝒩 l i j).vars ⊆ {l})
    (hunit : ∀ l < m, IsUnit ((𝒩 l).map constantCoeff))
    {Q : Type*} [Fintype Q] (cq : Q → K) (g₁ g₂ : Q → ι) (p : MvPolynomial ℕ K)
    (hp : p = ∑ q, C (cq q) * ((List.range m).map 𝒩).prod (g₁ q) (g₂ q))
    (hdiv : (∏ i ∈ Finset.range m, X i) ∣ p) (hp0 : p ≠ 0) :
    m + 1 ≤ Fintype.card ι * Fintype.card ι := by
  classical
  -- derece sınırı
  set D : ℕ := 1 + ∑ l ∈ Finset.range m, ∑ i, ∑ j, (𝒩 l i j).degreeOf l with hDdef
  have hdeg : ∀ l < m, ∀ i j, (𝒩 l i j).degreeOf l < D := by
    intro l hl i j
    have h1 : (𝒩 l i j).degreeOf l ≤ ∑ j', (𝒩 l i j').degreeOf l :=
      Finset.single_le_sum (f := fun j' => (𝒩 l i j').degreeOf l) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have h2 : ∑ j', (𝒩 l i j').degreeOf l ≤ ∑ i', ∑ j', (𝒩 l i' j').degreeOf l :=
      Finset.single_le_sum (f := fun i' => ∑ j', (𝒩 l i' j').degreeOf l)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h3 : ∑ i', ∑ j', (𝒩 l i' j').degreeOf l ≤
        ∑ l' ∈ Finset.range m, ∑ i', ∑ j', (𝒩 l' i' j').degreeOf l' :=
      Finset.single_le_sum (f := fun l' => ∑ i', ∑ j', (𝒩 l' i' j').degreeOf l')
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hl)
    omega
  -- katsayı matrisleri
  let N : ℕ → ℕ → Matrix ι ι K := fun l d =>
    if l < m then Matrix.of fun i j => (𝒩 l i j).coeff (Finsupp.single l d)
    else if d = 0 then 1 else 0
  have hD : ∀ l d, D ≤ d → N l d = 0 := by
    intro l d hd
    by_cases hl : l < m
    · simp only [N, hl, ↓reduceIte]
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, Matrix.zero_apply]
      by_contra hne
      have hm : Finsupp.single l d ∈ (𝒩 l i j).support := by
        simpa [MvPolynomial.mem_support_iff] using hne
      have := monomial_le_degreeOf l hm
      have := hdeg l hl i j
      simp at *
      omega
    · have hd0 : ¬ d = 0 := by omega
      simp only [N, hl, hd0, ↓reduceIte]
  have hN0 : ∀ l, IsUnit (N l 0) := by
    intro l
    by_cases hl : l < m
    · simp only [N, hl, ↓reduceIte]
      convert hunit l hl using 1
      refine Matrix.ext fun i j => ?_
      simp [Matrix.map_apply, constantCoeff, Finsupp.single_zero]
    · simp only [N, hl, ↓reduceIte]
      exact isUnit_one
  -- işlevsel
  let ℓ : Matrix ι ι K →ₗ[K] K :=
    { toFun := fun M => ∑ q, cq q * M (g₁ q) (g₂ q)
      map_add' := by
        intro M M'
        simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c M
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        ring }
  -- uni N D l = 𝒩 l (köprü altında)
  have huni : ∀ l < m, matPolyHom (uni N D l) = 𝒩 l := by
    intro l hl
    refine Matrix.ext fun i j => ?_
    rw [uni, map_sum, Matrix.sum_apply]
    simp only [matPolyHom_single_apply, N, hl, ↓reduceIte, Matrix.of_apply]
    exact (eq_sum_univariate (𝒩 l i j) l D (hvars l hl i j) (hdeg l hl i j)).symm
  have hprod : matPolyHom (roabpProd N D m) = ((List.range m).map 𝒩).prod := by
    rw [roabpProd, ordProd_eq_list_prod, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro l hl
    exact huni l (List.mem_range.mp hl)
  have heq : roabpPoly ℓ N D m = p := by
    apply MvPolynomial.ext
    intro e
    rw [coeff_roabpPoly, hp, coeff_sum]
    simp only [coeff_C_mul]
    simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← hprod, coeff_matPolyHom]
  have hrank := rank_obstruction_roabp (K := K) (A := Matrix ι ι K) m D N hD hN0 ℓ
    (by rw [heq]; exact hdiv) (by rw [heq]; exact hp0)
  rw [Module.finrank_matrix, Module.finrank_self, mul_one] at hrank
  exact hrank

end Bridge

end NexusPit
