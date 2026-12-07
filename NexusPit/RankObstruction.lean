import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
NEXUS-PIT — NX-086, Aşama 2, madde 1–3.

Rank engeli (NX-081 Bölüm 6, NX-083 AC adım 12): sabit katsayıları tersinir olan bir
ROABP'nin (her değişken tek bir matris çarpanında) hesapladığı ve bütün değişkenlerin
çarpımına bölünen sıfırdan farklı bir polinom en çok `finrank − 1` değişken içerebilir.

Bu dosyadaki teoremler ROABP'yi KATSAYI DÜZEYİNDE ifade eder: polinomun `e` üs vektörlü
katsayısı `ℓ (N 0 (e 0) * N 1 (e 1) * ⋯ * N (m-1) (e (m-1)))` biçimindedir. Bir matris
polinomları çarpımının gerçekten bu katsayıları verdiği (açılım lemması) ayrı bir
yükümlülüktür ve bu dosyada kanıtlanmamıştır; bkz. `NexusPit.lean` başındaki not.
-/

namespace NexusPit

/-! ### Sıralı (değişmeli olmayan) çarpım -/

section OrdProd

variable {A : Type*} [Monoid A]

/-- `ordProd f n = f 0 * f 1 * ⋯ * f (n - 1)`, soldan sağa. -/
def ordProd (f : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 => ordProd f n * f n

@[simp] theorem ordProd_zero (f : ℕ → A) : ordProd f 0 = 1 := rfl

theorem ordProd_succ (f : ℕ → A) (n : ℕ) : ordProd f (n + 1) = ordProd f n * f n := rfl

theorem ordProd_add (f : ℕ → A) (a b : ℕ) :
    ordProd f (a + b) = ordProd f a * ordProd (fun t => f (a + t)) b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, ordProd_succ, ih, ordProd_succ, mul_assoc]

theorem ordProd_congr {f g : ℕ → A} {n : ℕ} (h : ∀ l < n, f l = g l) :
    ordProd f n = ordProd g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ordProd_succ, ordProd_succ, ih (fun l hl => h l (Nat.lt_succ_of_lt hl)),
      h n (Nat.lt_succ_self n)]

theorem ordProd_eq_one {f : ℕ → A} {n : ℕ} (h : ∀ l < n, f l = 1) : ordProd f n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ordProd_succ, ih (fun l hl => h l (Nat.lt_succ_of_lt hl)), h n (Nat.lt_succ_self n),
      mul_one]

theorem isUnit_ordProd {f : ℕ → A} (h : ∀ l, IsUnit (f l)) (n : ℕ) : IsUnit (ordProd f n) := by
  induction n with
  | zero => exact isUnit_one
  | succ n ih => rw [ordProd_succ]; exact ih.mul (h n)

end OrdProd

/-! ### Üçgensel eşleme ⇒ doğrusal bağımsızlık -/

/-- `f j (u i) = 0` (i < j) ve `f j (u j) ≠ 0` ise `u` doğrusal bağımsızdır. -/
theorem linearIndependent_of_triangular {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (u : Fin n → V) (f : Fin n → V →ₗ[K] K)
    (hlow : ∀ i j : Fin n, i < j → f j (u i) = 0)
    (hdiag : ∀ j, f j (u j) ≠ 0) : LinearIndependent K u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ j : Fin n, (∀ k : Fin n, j < k → g k = 0) → g j = 0 := by
    intro j hj
    have h1 : f j (∑ i, g i • u i) = 0 := by rw [hg, map_zero]
    rw [map_sum] at h1
    simp only [map_smul, smul_eq_mul] at h1
    rw [Finset.sum_eq_single j] at h1
    · exact (mul_eq_zero.mp h1).resolve_right (hdiag j)
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · rw [hlow i j h, mul_zero]
      · rw [hj i h, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have step : ∀ d : ℕ, ∀ j : Fin n, n - j.val ≤ d → g j = 0 := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have := j.isLt
      omega
    | succ d ih =>
      intro j hj
      apply key
      intro k hk
      apply ih
      have hk' : j.val < k.val := hk
      have := k.isLt
      omega
  intro j
  exact step n j (Nat.sub_le n j.val)

/-! ### Rank engeli: normalleştirilmiş hâl (`N l 0 = 1`) -/

section Rank

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Ara orta kesimi `1` ile değiştirilmiş çarpım: `[i, j)` aralığındaki çarpanlar silinir. -/
theorem ordProd_hole (T : ℕ → A) {i j m : ℕ} (hij : i ≤ j) (hjm : j ≤ m) (G : ℕ → A)
    (hG1 : ∀ l, i ≤ l → l < j → G l = 1) (hG2 : ∀ l, (l < i ∨ j ≤ l) → G l = T l) :
    ordProd G m = ordProd T i * ordProd (fun t => T (j + t)) (m - j) := by
  have hm : m = i + ((j - i) + (m - j)) := by omega
  have e1 : ordProd G i = ordProd T i :=
    ordProd_congr (fun l hl => hG2 l (Or.inl hl))
  have e2 : ordProd (fun t => G (i + t)) (j - i) = 1 :=
    ordProd_eq_one (fun t ht => hG1 (i + t) (Nat.le_add_right i t) (by omega))
  have e3 : ordProd (fun t => G (i + ((j - i) + t))) (m - j) =
      ordProd (fun t => T (j + t)) (m - j) := by
    apply ordProd_congr
    intro t _
    have hj : i + ((j - i) + t) = j + t := by omega
    rw [hj]
    exact hG2 (j + t) (Or.inr (Nat.le_add_right j t))
  calc ordProd G m = ordProd G (i + ((j - i) + (m - j))) := by rw [← hm]
    _ = ordProd G i * (ordProd (fun t => G (i + t)) (j - i) *
          ordProd (fun t => G (i + ((j - i) + t))) (m - j)) := by
        rw [ordProd_add, ordProd_add]
    _ = ordProd T i * ordProd (fun t => T (j + t)) (m - j) := by
        rw [e1, e2, e3, one_mul]

/-- **Rank engeli (normalleştirilmiş).** `N l 0 = 1` olsun. Bir `e` için
`ℓ (∏ N l (e l)) ≠ 0` iken, ilk `m` koordinattan biri `0` olan her `e'` için
`ℓ (∏ N l (e' l)) = 0` ise `m + 1 ≤ finrank K A`. -/
theorem rank_obstruction_normalized [Module.Finite K A]
    (m : ℕ) (N : ℕ → ℕ → A) (hN0 : ∀ l, N l 0 = 1) (ℓ : A →ₗ[K] K) (e : ℕ → ℕ)
    (hvanish : ∀ e' : ℕ → ℕ, (∃ l < m, e' l = 0) →
      ℓ (ordProd (fun l => N l (e' l)) m) = 0)
    (hlam : ℓ (ordProd (fun l => N l (e l)) m) ≠ 0) :
    m + 1 ≤ Module.finrank K A := by
  classical
  set T : ℕ → A := fun l => N l (e l) with hT
  let u : Fin (m + 1) → A := fun i => ordProd T i.val
  let w : Fin (m + 1) → A := fun j => ordProd (fun t => T (j.val + t)) (m - j.val)
  let f : Fin (m + 1) → A →ₗ[K] K := fun j => ℓ.comp (LinearMap.mulRight K (w j))
  have hf : ∀ i j, f j (u i) = ℓ (u i * w j) := fun i j => rfl
  have hli : LinearIndependent K u := by
    apply linearIndependent_of_triangular u f
    · intro i j hij
      have hij' : i.val < j.val := hij
      have hjm : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
      rw [hf]
      let e' : ℕ → ℕ := fun l => if i.val ≤ l ∧ l < j.val then 0 else e l
      have hhole := ordProd_hole T (le_of_lt hij') hjm (fun l => N l (e' l))
        (fun l h1 h2 => by simp [e', h1, h2, hN0])
        (fun l hl => by
          have : ¬ (i.val ≤ l ∧ l < j.val) := by omega
          simp [e', this, hT])
      rw [← hhole]
      apply hvanish
      exact ⟨i.val, by omega, by simp [e']; omega⟩
    · intro j
      rw [hf]
      have hjm : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
      have : u j * w j = ordProd T m := by
        have h := ordProd_add T j.val (m - j.val)
        rw [Nat.add_sub_cancel' hjm] at h
        exact h.symm
      rw [this]
      exact hlam
  have := hli.fintype_card_le_finrank
  simpa using this

/-! ### Normalleştirme: `N l 0` yalnız tersinir -/

/-- **Rank engeli.** Sabit katsayılar `N l 0` yalnız tersinir olsun; sonuç aynıdır.
Kanıt: `C l = N l 0`, `D l = C 0 ⋯ C l`, `P l d = D (l-1) · N l d · D l⁻¹` ile
`P l 0 = 1` ve `∏ N l (e l) = (∏ P l (e l)) · (C 0 ⋯ C (m-1))`. -/
theorem rank_obstruction [Module.Finite K A]
    (m : ℕ) (N : ℕ → ℕ → A) (hN0 : ∀ l, IsUnit (N l 0)) (ℓ : A →ₗ[K] K) (e : ℕ → ℕ)
    (hvanish : ∀ e' : ℕ → ℕ, (∃ l < m, e' l = 0) →
      ℓ (ordProd (fun l => N l (e' l)) m) = 0)
    (hlam : ℓ (ordProd (fun l => N l (e l)) m) ≠ 0) :
    m + 1 ≤ Module.finrank K A := by
  set C : ℕ → A := fun l => N l 0 with hC
  have hCu : ∀ l, IsUnit (C l) := hN0
  -- Önek çarpımları: Dp l = C 0 ⋯ C (l-1)
  set Dp : ℕ → A := fun l => ordProd C l with hDp
  have hDpu : ∀ l, IsUnit (Dp l) := fun l => isUnit_ordProd hCu l
  let P : ℕ → ℕ → A := fun l d => Dp l * N l d * Ring.inverse (Dp (l + 1))
  have hP0 : ∀ l, P l 0 = 1 := by
    intro l
    change Dp l * N l 0 * Ring.inverse (Dp (l + 1)) = 1
    have : Dp l * N l 0 = Dp (l + 1) := by simp [hDp, hC, ordProd_succ]
    rw [this, Ring.mul_inverse_cancel _ (hDpu (l + 1))]
  -- Teleskop: ∏ P = (∏ N) · (Dp n)⁻¹
  have tele : ∀ (e' : ℕ → ℕ) (n : ℕ),
      ordProd (fun l => P l (e' l)) n = ordProd (fun l => N l (e' l)) n * Ring.inverse (Dp n) := by
    intro e' n
    induction n with
    | zero => simp [hDp]
    | succ n ih =>
      rw [ordProd_succ, ih, ordProd_succ]
      change ordProd (fun l => N l (e' l)) n * Ring.inverse (Dp n) *
          (Dp n * N n (e' n) * Ring.inverse (Dp (n + 1))) =
        ordProd (fun l => N l (e' l)) n * N n (e' n) * Ring.inverse (Dp (n + 1))
      have hinv : Ring.inverse (Dp n) * Dp n = 1 := Ring.inverse_mul_cancel _ (hDpu n)
      calc ordProd (fun l => N l (e' l)) n * Ring.inverse (Dp n) *
            (Dp n * N n (e' n) * Ring.inverse (Dp (n + 1)))
          = ordProd (fun l => N l (e' l)) n * (Ring.inverse (Dp n) * Dp n) *
              N n (e' n) * Ring.inverse (Dp (n + 1)) := by simp only [mul_assoc]
        _ = ordProd (fun l => N l (e' l)) n * N n (e' n) * Ring.inverse (Dp (n + 1)) := by
              rw [hinv, mul_one]
  have back : ∀ e' : ℕ → ℕ,
      ordProd (fun l => N l (e' l)) m = ordProd (fun l => P l (e' l)) m * Dp m := by
    intro e'
    rw [tele, mul_assoc, Ring.inverse_mul_cancel _ (hDpu m), mul_one]
  let ℓ' : A →ₗ[K] K := ℓ.comp (LinearMap.mulRight K (Dp m))
  have hℓ' : ∀ e' : ℕ → ℕ,
      ℓ' (ordProd (fun l => P l (e' l)) m) = ℓ (ordProd (fun l => N l (e' l)) m) := by
    intro e'
    rw [back e']
    rfl
  apply rank_obstruction_normalized m P hP0 ℓ' e
  · intro e' he'
    rw [hℓ']
    exact hvanish e' he'
  · rw [hℓ']
    exact hlam

end Rank

/-! ### Polinom bağlantısı: `∏ Xᵢ ∣ F` ⇒ sıfır üslü katsayılar sıfır -/

theorem coeff_eq_zero_of_prod_X_dvd {R : Type*} [CommRing R] {m : ℕ}
    (F : MvPolynomial (Fin m) R) (hdiv : (∏ i : Fin m, MvPolynomial.X i) ∣ F)
    (e : Fin m →₀ ℕ) (i : Fin m) (hi : e i = 0) : F.coeff e = 0 := by
  classical
  have hXi : (MvPolynomial.X i : MvPolynomial (Fin m) R) ∣ F :=
    dvd_trans (Finset.dvd_prod_of_mem (fun j => MvPolynomial.X j) (Finset.mem_univ i)) hdiv
  obtain ⟨G, rfl⟩ := hXi
  rw [MvPolynomial.coeff_X_mul']
  have : i ∉ e.support := by simp [hi]
  simp [this]

/-- **Rank engeli, polinom biçimi.** `F`'nin katsayıları sabit katsayıları tersinir bir
ROABP formülüyle veriliyorsa, `F ≠ 0` ve `∏ Xᵢ ∣ F` iken `m + 1 ≤ finrank K A`. -/
theorem rank_obstruction_mvPolynomial {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A]
    (m : ℕ) (N : ℕ → ℕ → A) (hN0 : ∀ l, IsUnit (N l 0)) (ℓ : A →ₗ[K] K)
    (F : MvPolynomial (Fin m) K)
    (hF : ∀ e : Fin m →₀ ℕ, F.coeff e =
      ℓ (ordProd (fun l => N l (if h : l < m then e ⟨l, h⟩ else 0)) m))
    (hdiv : (∏ i : Fin m, MvPolynomial.X i) ∣ F) (hF0 : F ≠ 0) :
    m + 1 ≤ Module.finrank K A := by
  classical
  obtain ⟨E, hE⟩ := MvPolynomial.ne_zero_iff.mp hF0
  apply rank_obstruction m N hN0 ℓ (fun l => if h : l < m then E ⟨l, h⟩ else 0)
  · intro e' ⟨l, hl, hl0⟩
    let E' : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => e' i.val)
    have h1 : F.coeff E' = 0 :=
      coeff_eq_zero_of_prod_X_dvd F hdiv E' ⟨l, hl⟩ (by simp [E', hl0])
    rw [hF E'] at h1
    have h2 : ordProd (fun l => N l (if h : l < m then E' ⟨l, h⟩ else 0)) m =
        ordProd (fun l => N l (e' l)) m := by
      apply ordProd_congr
      intro l hl
      simp [E', hl]
    rw [h2] at h1
    exact h1
  · rw [← hF E]
    exact hE

end NexusPit
