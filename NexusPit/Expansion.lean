import NexusPit.RankObstruction
import NexusPit.Triangular

/-!
NEXUS-PIT — NX-086, açılım lemması.

Değişmeli olmayan bir `A` cebirinde, değişkenleri merkezî ve birbiriyle değişmeli olan
çok değişkenli polinomlar `AddMonoidAlgebra A (ℕ →₀ ℕ)` ile modellenir. `x_l` değişkeninde
tek değişkenli `N_l(x_l) = Σ_{d<D} N l d · x_l^d` çarpanlarının sıralı çarpımı
`N_0(x_0) ⋯ N_{n-1}(x_{n-1})`'in `e` katsayısı `N 0 (e 0) ⋯ N (n-1) (e (n-1))`'dir
(`e`, `x_n, x_{n+1}, …` içermiyorsa; aksi hâlde 0).

ROABP'nin hesapladığı skaler polinom `roabpPoly ℓ N D m`, ℓ'nin bu çarpımın katsayılarına
uygulanmasıyla TANIMLANIR. Böylece `rank_obstruction_roabp`, `RankObstruction.lean`'deki
`hF` katsayı varsayımı olmadan ifade edilir.
-/

namespace NexusPit

section Expansion

variable {A : Type*} [Ring A]

/-- `x_l` değişkeninde tek değişkenli matris polinomu: `Σ_{d<D} N l d · x_l^d`. -/
noncomputable def uni (N : ℕ → ℕ → A) (D l : ℕ) : AddMonoidAlgebra A (ℕ →₀ ℕ) :=
  ∑ d ∈ Finset.range D, AddMonoidAlgebra.single (Finsupp.single l d) (N l d)

/-- ROABP'nin matris değerli polinomu: `N_0(x_0) · N_1(x_1) ⋯ N_{n-1}(x_{n-1})`. -/
noncomputable def roabpProd (N : ℕ → ℕ → A) (D n : ℕ) : AddMonoidAlgebra A (ℕ →₀ ℕ) :=
  ordProd (uni N D) n

/-- `x`'in desteğindeki tek terimliler `x_n` içermiyorsa, `x · (a·x_n^d)`'nin `e` katsayısı
`e n = d` iken `x`'in `e[n ↦ 0]` katsayısı çarpı `a`, aksi hâlde 0'dır. -/
theorem coeff_mul_single_var (x : AddMonoidAlgebra A (ℕ →₀ ℕ)) (n d : ℕ) (a : A)
    (hx : ∀ m ∈ x.coeff.support, m n = 0) (e : ℕ →₀ ℕ) :
    (x * AddMonoidAlgebra.single (Finsupp.single n d) a).coeff e =
      if e n = d then x.coeff (Finsupp.update e n 0) * a else 0 := by
  classical
  split_ifs with h
  · apply AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul
    intro m' hm'
    have hm'n := hx m' hm'
    constructor
    · intro h1
      ext l
      by_cases hl : l = n
      · subst hl
        simp [Finsupp.update_apply, hm'n]
      · have := DFunLike.congr_fun h1 l
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Ne.symm hl,
          ite_false, add_zero] at this
        simp [Finsupp.update_apply, hl, this]
    · intro h2
      subst h2
      ext l
      by_cases hl : l = n
      · subst hl
        simp [h]
      · simp [hl]
  · rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (Finsupp.update e n 1)]
    · have hnot : Finsupp.update e n 1 ∉ x.coeff.support := by
        intro hmem
        have := hx _ hmem
        simp [Finsupp.update_apply] at this
      rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
    · intro m' hm'
      have hm'n := hx m' hm'
      constructor
      · intro h1
        exfalso
        have := DFunLike.congr_fun h1 n
        simp [hm'n] at this
        exact h this.symm
      · intro h2
        exfalso
        have := DFunLike.congr_fun h2 n
        simp [Finsupp.update_apply, hm'n] at this

open Classical in
/-- **Açılım lemması.** `N l d = 0` (d ≥ D) iken `N_0(x_0) ⋯ N_{n-1}(x_{n-1})`'in
`e` katsayısı, `e` yalnız `x_0, …, x_{n-1}`'i içeriyorsa `N 0 (e 0) ⋯ N (n-1) (e (n-1))`,
aksi hâlde 0'dır. Çarpım sırası korunur; `A`'da değişmelilik varsayılmaz. -/
theorem coeff_roabpProd (N : ℕ → ℕ → A) (D : ℕ) (hD : ∀ l d, D ≤ d → N l d = 0) :
    ∀ (n : ℕ) (e : ℕ →₀ ℕ), (roabpProd N D n).coeff e =
      if (∀ l, n ≤ l → e l = 0) then ordProd (fun l => N l (e l)) n else 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro e
    rw [roabpProd, ordProd_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    by_cases he : e = 0
    · subst he
      simp
    · have hne : ¬ ∀ l, 0 ≤ l → e l = 0 := by
        intro hall
        exact he (Finsupp.ext fun l => hall l (Nat.zero_le l))
      rw [ite_eq_right hne, Finsupp.single_apply, ite_eq_right (Ne.symm he)]
  | succ n ih =>
    intro e
    have hsupp : ∀ m ∈ (roabpProd N D n).coeff.support, m n = 0 := by
      intro m hm
      rw [Finsupp.mem_support_iff, ih m] at hm
      by_cases hc : ∀ l, n ≤ l → m l = 0
      · exact hc n le_rfl
      · exact absurd (ite_eq_right hc) hm
    have hstep : (roabpProd N D (n + 1)).coeff e =
        (roabpProd N D n).coeff (Finsupp.update e n 0) * N n (e n) := by
      have h1 : roabpProd N D (n + 1) =
          ∑ d ∈ Finset.range D, roabpProd N D n *
            AddMonoidAlgebra.single (Finsupp.single n d) (N n d) := by
        rw [roabpProd, ordProd_succ, uni, Finset.mul_sum]
        rfl
      rw [h1, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp_rw [coeff_mul_single_var _ n _ _ hsupp e]
      rw [Finset.sum_ite_eq]
      split_ifs with hmem
      · rfl
      · rw [Finset.mem_range, not_lt] at hmem
        rw [hD n (e n) hmem, mul_zero]
    rw [hstep, ih]
    have hcond : (∀ l, n ≤ l → (Finsupp.update e n 0) l = 0) ↔ (∀ l, n + 1 ≤ l → e l = 0) := by
      constructor
      · intro h l hl
        have := h l (by omega)
        rwa [Finsupp.update_apply, ite_eq_right (by omega)] at this
      · intro h l hl
        rw [Finsupp.update_apply]
        split_ifs with hln
        · rfl
        · exact h l (by omega)
    have hprod : ordProd (fun l => N l ((Finsupp.update e n 0) l)) n =
        ordProd (fun l => N l (e l)) n := by
      apply ordProd_congr
      intro l hl
      rw [Finsupp.update_apply, ite_eq_right (by omega)]
    by_cases hc : ∀ l, n + 1 ≤ l → e l = 0
    · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, hprod, ordProd_succ]
    · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc, zero_mul]

end Expansion

section Polynomial

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- ROABP'nin hesapladığı skaler polinom: `ℓ (N_0(x_0) ⋯ N_{m-1}(x_{m-1}))`,
ℓ katsayılara uygulanarak. -/
noncomputable def roabpPoly (ℓ : A →ₗ[K] K) (N : ℕ → ℕ → A) (D m : ℕ) : MvPolynomial ℕ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange ℓ (map_zero ℓ) (roabpProd N D m).coeff)

theorem coeff_roabpPoly (ℓ : A →ₗ[K] K) (N : ℕ → ℕ → A) (D m : ℕ) (e : ℕ →₀ ℕ) :
    (roabpPoly ℓ N D m).coeff e = ℓ ((roabpProd N D m).coeff e) := by
  simp [roabpPoly]

theorem coeff_eq_zero_of_X_dvd {σ R : Type*} [CommRing R] (F : MvPolynomial σ R) (i : σ)
    (h : MvPolynomial.X i ∣ F) (e : σ →₀ ℕ) (hi : e i = 0) : F.coeff e = 0 := by
  classical
  obtain ⟨G, rfl⟩ := h
  rw [MvPolynomial.coeff_X_mul']
  have : i ∉ e.support := by simp [hi]
  simp [this]

/-- **Rank engeli, açılım varsayımı olmadan.** `N l d = 0` (d ≥ D) ve `N l 0` tersinir
olsun. ROABP'nin hesapladığı `roabpPoly ℓ N D m` sıfırdan farklıysa ve
`x_0 ⋯ x_{m-1}`'e bölünüyorsa `m + 1 ≤ finrank K A`. -/
theorem rank_obstruction_roabp [Module.Finite K A] (m D : ℕ) (N : ℕ → ℕ → A)
    (hD : ∀ l d, D ≤ d → N l d = 0) (hN0 : ∀ l, IsUnit (N l 0)) (ℓ : A →ₗ[K] K)
    (hdiv : (∏ i ∈ Finset.range m, MvPolynomial.X i) ∣ roabpPoly ℓ N D m)
    (hF0 : roabpPoly ℓ N D m ≠ 0) :
    m + 1 ≤ Module.finrank K A := by
  classical
  obtain ⟨E, hE⟩ := MvPolynomial.ne_zero_iff.mp hF0
  rw [coeff_roabpPoly, coeff_roabpProd N D hD] at hE
  by_cases hc : ∀ l, m ≤ l → E l = 0
  · rw [ite_eq_left hc] at hE
    apply rank_obstruction m N hN0 ℓ (fun l => E l)
    · intro e' ⟨l, hl, hl0⟩
      let E' : ℕ →₀ ℕ := ∑ j ∈ Finset.range m, Finsupp.single j (e' j)
      have hE'apply : ∀ j, E' j = if j < m then e' j else 0 := by
        intro j
        simp only [E', Finsupp.finsetSum_apply, Finsupp.single_apply]
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_range]
      have hXl : (MvPolynomial.X l : MvPolynomial ℕ K) ∣ roabpPoly ℓ N D m :=
        dvd_trans (Finset.dvd_prod_of_mem (fun j => MvPolynomial.X j)
          (Finset.mem_range.mpr hl)) hdiv
      have h0 := coeff_eq_zero_of_X_dvd _ l hXl E' (by rw [hE'apply, ite_eq_left hl, hl0])
      rw [coeff_roabpPoly, coeff_roabpProd N D hD] at h0
      have hcE' : ∀ j, m ≤ j → E' j = 0 := by
        intro j hj
        rw [hE'apply, ite_eq_right (by omega)]
      rw [ite_eq_left hcE'] at h0
      have hprod : ordProd (fun j => N j (E' j)) m = ordProd (fun j => N j (e' j)) m := by
        apply ordProd_congr
        intro j hj
        rw [hE'apply, ite_eq_left hj]
      rw [hprod] at h0
      exact h0
    · exact hE
  · rw [ite_eq_right hc, map_zero] at hE
    exact absurd rfl hE

/-- k bloklu üçgensel cebir için: `m + 1 ≤ 3^k`. -/
theorem rank_obstruction_roabp_triangular (k m D : ℕ)
    (N : ℕ → ℕ → PiTensorProduct K (fun _ : Fin k => upperTri K))
    (hD : ∀ l d, D ≤ d → N l d = 0) (hN0 : ∀ l, IsUnit (N l 0))
    (ℓ : PiTensorProduct K (fun _ : Fin k => upperTri K) →ₗ[K] K)
    (hdiv : (∏ i ∈ Finset.range m, MvPolynomial.X i) ∣ roabpPoly ℓ N D m)
    (hF0 : roabpPoly ℓ N D m ≠ 0) :
    m + 1 ≤ 3 ^ k := by
  have h := rank_obstruction_roabp m D N hD hN0 ℓ hdiv hF0
  rwa [finrank_upperTri_piTensor] at h

/-- Read-5: ROABP'nin hesapladığı polinom en çok 242 değişkenin çarpımına bölünebilir. -/
theorem rank_obstruction_roabp_read5 (m D : ℕ)
    (N : ℕ → ℕ → PiTensorProduct K (fun _ : Fin 5 => upperTri K))
    (hD : ∀ l d, D ≤ d → N l d = 0) (hN0 : ∀ l, IsUnit (N l 0))
    (ℓ : PiTensorProduct K (fun _ : Fin 5 => upperTri K) →ₗ[K] K)
    (hdiv : (∏ i ∈ Finset.range m, MvPolynomial.X i) ∣ roabpPoly ℓ N D m)
    (hF0 : roabpPoly ℓ N D m ≠ 0) :
    m ≤ 242 := by
  have h := rank_obstruction_roabp_triangular 5 m D N hD hN0 ℓ hdiv hF0
  norm_num at h
  omega

end Polynomial

end NexusPit
