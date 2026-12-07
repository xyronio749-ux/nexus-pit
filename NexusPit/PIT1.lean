import NexusPit.Item11
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Division

/-!
NEXUS-PIT — madde 12 (1): küçük destek, vuruş noktası ve kaydırılmış PIT ölçütü.

* `coeff_killOut`: `S` dışındaki değişkenleri sıfırlamak, desteği `S`'ye sığmayan monomları siler.
* `small_support`: read-k, NX hipotezi, `p ≠ 0` ⇒ `p`'de desteği `NK k`'dan küçük bir monom vardır
  (en küçük destekli monom + sıfırlama + `representation_hardness_set`).
* `exists_grid_nonzero`: her değişkende derecesi ≤ k, değişkenleri `T`'de olan sıfırdan farklı
  polinom, `{0, …, k}` ızgarasının `T` üzerindeki bir noktasında sıfır değildir (birleşimsel
  Nullstellensatz; karakteristik 0).
* `hitting_point`: aynı koşullarda `{0, …, k}` değerli, desteği `< NK k` ve formülün değişkenleri
  içinde olan bir noktada `p ≠ 0`.
* `pit_criterion`: `σ`'da kök dışındaki bütün alt formüller sıfır değilse
  `p = 0 ⇔` bütün vuruş noktalarında `p(σ + x) = 0`.
-/

namespace NexusPit

namespace Formula

open MvPolynomial

section Kill

variable {K : Type*} [Field K]

/-- `S` dışındaki değişkenleri sıfırlayan yerine koyma. -/
noncomputable def killOut (S : Finset ℕ) : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K :=
  aeval (fun j => if j ∈ S then X j else 0)

theorem killOut_monomial (S : Finset ℕ) (s : ℕ →₀ ℕ) (a : K) :
    killOut S (monomial s a) = if s.support ⊆ S then monomial s a else 0 := by
  classical
  rw [killOut, aeval_monomial]
  split_ifs with h
  · rw [monomial_eq, MvPolynomial.algebraMap_eq]
    congr 1
    unfold Finsupp.prod
    refine Finset.prod_congr rfl (fun i hi => ?_)
    change (if i ∈ S then X i else 0) ^ s i = X i ^ s i
    simp only [h hi, ↓reduceIte]
  · obtain ⟨i, hi, hiS⟩ := Finset.not_subset.mp h
    have h0 : (fun i k => (if i ∈ S then (X i : MvPolynomial ℕ K) else 0) ^ k) i (s i) = 0 := by
      change (if i ∈ S then X i else 0) ^ s i = 0
      simp only [hiS, ↓reduceIte]
      exact zero_pow (Finsupp.mem_support_iff.mp hi)
    rw [Finsupp.prod, Finset.prod_eq_zero hi h0, mul_zero]

theorem coeff_killOut (S : Finset ℕ) (p : MvPolynomial ℕ K) (m : ℕ →₀ ℕ) :
    (killOut S p).coeff m = if m.support ⊆ S then p.coeff m else 0 := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  simp only [killOut_monomial]
  rw [Finset.sum_eq_single m]
  · split_ifs <;> simp [coeff_monomial]
  · intro v _ hvm
    split_ifs <;> simp [coeff_monomial, hvm]
  · intro hm
    rw [MvPolynomial.mem_support_iff, not_not] at hm
    split_ifs <;> simp [hm]

theorem eval_zeroVars (Z : ℕ → Prop) [DecidablePred Z] (x : ℕ → K) :
    ∀ F : Formula K, eval x (F.zeroVars Z).toPoly = eval (fun j => if Z j then 0 else x j) F.toPoly
  | leaf j a b => by
      unfold zeroVars
      split_ifs with h <;> simp [toPoly, h]
  | const c => by simp [zeroVars, toPoly]
  | add α β L R => by simp [zeroVars, toPoly, eval_zeroVars Z x L, eval_zeroVars Z x R]
  | mul α β L R => by simp [zeroVars, toPoly, eval_zeroVars Z x L, eval_zeroVars Z x R]

theorem eval_shift (σ x : ℕ → K) :
    ∀ F : Formula K, eval x (F.shift σ).toPoly = eval (fun j => x j + σ j) F.toPoly
  | leaf j a b => by
      simp only [shift, toPoly, map_add, map_mul, eval_C, eval_X]
      ring
  | const c => by simp [shift, toPoly]
  | add α β L R => by simp [shift, toPoly, eval_shift σ x L, eval_shift σ x R]
  | mul α β L R => by simp [shift, toPoly, eval_shift σ x L, eval_shift σ x R]

theorem shift_shift_neg (σ : ℕ → K) : ∀ F : Formula K, (F.shift σ).shift (-σ) = F
  | leaf j a b => by
      simp only [shift, Pi.neg_apply, leaf.injEq, true_and]
      ring
  | const c => rfl
  | add α β L R => by simp [shift, shift_shift_neg σ L, shift_shift_neg σ R]
  | mul α β L R => by simp [shift, shift_shift_neg σ L, shift_shift_neg σ R]

theorem toPoly_eq_zero_of_shift {σ : ℕ → K} {F : Formula K} (h : (F.shift σ).toPoly = 0) :
    F.toPoly = 0 := by
  rw [← shift_shift_neg σ F, toPoly_shift, h, map_zero]

theorem leafList_shift (σ : ℕ → K) : ∀ F : Formula K, (F.shift σ).leafList = F.leafList
  | leaf j a b => rfl
  | const c => rfl
  | add α β L R => by simp [shift, leafList, leafList_shift σ L, leafList_shift σ R]
  | mul α β L R => by simp [shift, leafList, leafList_shift σ L, leafList_shift σ R]

/-- Formülün değişkenleri. -/
def leafVars (F : Formula K) : Finset ℕ := by
  classical
  exact (F.leafList.map Prod.snd).toFinset

end Kill

section SmallSupport

variable {K : Type*} [Field K]

/-- **Küçük destek lemması.** -/
theorem small_support (F : Formula K) (k : ℕ) (hk : F.ReadK k) (hH : F.NonzeroAtZero)
    (hne : F.toPoly ≠ 0) :
    ∃ m ∈ F.toPoly.support, m.support.card < NK k ∧
      (F.zeroVars (fun j => j ∉ m.support)).toPoly = killOut m.support F.toPoly ∧
      (F.zeroVars (fun j => j ∉ m.support)).toPoly ≠ 0 := by
  classical
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image F.toPoly.support
    (fun m => m.support.card) (support_nonempty.mpr hne)
  set S := m.support with hS
  have hG : (F.zeroVars (fun j => j ∉ S)).toPoly = killOut S F.toPoly := by
    rw [toPoly_zeroVars]
    unfold killOut
    have e : (fun j => if j ∉ S then (0 : MvPolynomial ℕ K) else X j) =
        (fun j => if j ∈ S then X j else 0) := by
      funext j
      by_cases hj : j ∈ S <;> simp [hj]
    rw [e]
  have hq0 : (F.zeroVars (fun j => j ∉ S)).toPoly ≠ 0 := by
    intro h
    have e := coeff_killOut S F.toPoly m
    rw [← hG, h, show (0 : MvPolynomial ℕ K).coeff m = 0 from rfl] at e
    simp only [hS, subset_refl, ↓reduceIte] at e
    exact (MvPolynomial.mem_support_iff.mp hm) e.symm
  have hdiv : (∏ i ∈ S, X i) ∣ (F.zeroVars (fun j => j ∉ S)).toPoly := by
    rw [show (∏ i ∈ S, (X i : MvPolynomial ℕ K)) = monomial (∑ i ∈ S, Finsupp.single i 1) 1 by
      rw [monomial_sum_one]; rfl]
    rw [monomial_one_dvd_iff_modMonomial_eq_zero]
    apply MvPolynomial.ext
    intro m'
    by_cases hle : (∑ i ∈ S, Finsupp.single i 1) ≤ m'
    · rw [coeff_modMonomial_of_le _ hle]
      rfl
    · rw [coeff_modMonomial_of_not_le _ hle]
      change (F.zeroVars (fun j => j ∉ S)).toPoly.coeff m' = 0
      rw [hG, coeff_killOut]
      split_ifs with hsub
      · by_contra hne'
        have hm' : m' ∈ F.toPoly.support := MvPolynomial.mem_support_iff.mpr hne'
        have hc := hmin m' hm'
        have heq : m'.support = S := Finset.eq_of_subset_of_card_le hsub hc
        apply hle
        intro i
        rw [Finsupp.finsetSum_apply]
        by_cases hi : i ∈ S
        · rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji])
            (fun h => absurd hi h), Finsupp.single_eq_same]
          rw [← heq] at hi
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
        · rw [Finset.sum_eq_zero (fun j hj => by
            simp [show j ≠ i from fun e => hi (e ▸ hj)])]
          exact Nat.zero_le _
      · rfl
  have hcard := representation_hardness_set (F.zeroVars (fun j => j ∉ S)) k S
    (hk.zeroVars _) hq0 (hH.zeroVars _) hdiv
  exact ⟨m, hm, hcard, hG, hq0⟩

/-- **Izgara lemması** (birleşimsel Nullstellensatz, karakteristik 0). -/
theorem exists_grid_nonzero [CharZero K] (q : MvPolynomial ℕ K) (T : Finset ℕ) (k : ℕ)
    (hv : q.vars ⊆ T) (hdeg : ∀ i, q.degreeOf i ≤ k) (hq : q ≠ 0) :
    ∃ x : ℕ → K, (∀ i, ∃ a ≤ k, x i = (a : K)) ∧ (∀ i ∉ T, x i = 0) ∧ eval x q ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨q', hq'⟩ := exists_rename_eq_of_vars_subset_range q ((↑) : T → ℕ)
    Subtype.val_injective (by
      intro i hi
      exact ⟨⟨i, hv (Finset.mem_coe.mp hi)⟩, rfl⟩)
  let G : Finset K := (Finset.range (k + 1)).image (fun a : ℕ => (a : K))
  have hGcard : G.card = k + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hzero : q' = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset q' (fun _ => G)
    · intro i
      rw [hGcard, ← degreeOf_rename_of_injective Subtype.val_injective, hq']
      exact Nat.lt_succ_of_le (hdeg i)
    · intro y hy
      let x : ℕ → K := fun j => if h : j ∈ T then y ⟨j, h⟩ else 0
      have hx1 : ∀ i, ∃ a ≤ k, x i = (a : K) := by
        intro i
        by_cases h : i ∈ T
        · obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (hy ⟨i, h⟩)
          exact ⟨a, Nat.lt_succ_iff.mp (Finset.mem_range.mp ha), by simp [x, h, he]⟩
        · exact ⟨0, Nat.zero_le _, by simp [x, h]⟩
      have hx2 : ∀ i ∉ T, x i = 0 := fun i h => by simp [x, h]
      have := hcon x hx1 hx2
      rw [← hq', eval_rename] at this
      have hyx : y = x ∘ Subtype.val := by
        funext i
        simp [x]
      rw [hyx]
      exact this
  exact hq (by rw [← hq', hzero, map_zero])

/-- **Vuruş noktası.** -/
theorem hitting_point [CharZero K] (F : Formula K) (k : ℕ) (hk : F.ReadK k)
    (hH : F.NonzeroAtZero) (hne : F.toPoly ≠ 0) :
    ∃ T : Finset ℕ, T.card < NK k ∧ T ⊆ F.leafVars ∧ ∃ x : ℕ → K,
      (∀ i, ∃ a ≤ k, x i = (a : K)) ∧ (∀ i ∉ T, x i = 0) ∧ eval x F.toPoly ≠ 0 := by
  classical
  obtain ⟨m, hm, hcard, hG, hq0⟩ := small_support F k hk hH hne
  set S := m.support
  have hv : (F.zeroVars (fun j => j ∉ S)).toPoly.vars ⊆ S := by
    intro i hi
    obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).mp hi
    have hc := MvPolynomial.mem_support_iff.mp hd
    rw [hG, coeff_killOut] at hc
    split_ifs at hc with hsub
    · exact hsub hid
    · exact absurd rfl hc
  have hdeg : ∀ i, (F.zeroVars (fun j => j ∉ S)).toPoly.degreeOf i ≤ k :=
    degreeOf_le_of_readK (hk.zeroVars _)
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_grid_nonzero _ S k hv hdeg hq0
  have hS : S ⊆ F.leafVars := by
    intro i hi
    have hiv : i ∈ F.toPoly.vars := (mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩
    have := vars_toPoly_subset F hiv
    simpa [leafVars] using this
  refine ⟨S, hcard, hS, x, hx1, hx2, ?_⟩
  rw [eval_zeroVars] at hx3
  have hxe : (fun j => if j ∉ S then (0 : K) else x j) = x := by
    funext j
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [hj, hx2 j hj]
  rw [hxe] at hx3
  exact hx3

/-- **Kaydırılmış PIT ölçütü.** `σ`'da kök dışındaki bütün alt formüller sıfırdan farklıysa
polinom, ancak ve ancak bütün vuruş noktalarında (`{0..k}` değerli, desteği formülün
değişkenleri içinde ve `NK k`'dan küçük) `σ + x`'te sıfırsa sıfırdır. -/
theorem pit_criterion [CharZero K] (F : Formula K) (k : ℕ) (hk : F.ReadK k) (σ : ℕ → K)
    (hσ : ∀ G ∈ F.properSubs, eval σ G.toPoly ≠ 0) :
    F.toPoly = 0 ↔ ∀ x : ℕ → K, (∀ i, ∃ a ≤ k, x i = (a : K)) →
      (∃ T : Finset ℕ, T.card < NK k ∧ T ⊆ F.leafVars ∧ ∀ i ∉ T, x i = 0) →
      eval (fun j => x j + σ j) F.toPoly = 0 := by
  constructor
  · intro h x _ _
    rw [h, map_zero]
  · intro h
    by_contra hne
    have hne' : (F.shift σ).toPoly ≠ 0 := fun h0 => hne (toPoly_eq_zero_of_shift h0)
    have hH : (F.shift σ).NonzeroAtZero := (nonzeroAtZero_shift_iff σ F).mpr hσ
    obtain ⟨T, hT, hTV, x, hx1, hx2, hx3⟩ := hitting_point (F.shift σ) k (hk.shift σ) hH hne'
    have hTV' : T ⊆ F.leafVars := by
      simpa [leafVars, leafList_shift] using hTV
    rw [eval_shift] at hx3
    exact hx3 (h x hx1 ⟨T, hT, hTV', hx2⟩)

end SmallSupport

end Formula

end NexusPit
