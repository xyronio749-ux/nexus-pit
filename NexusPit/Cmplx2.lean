import NexusPit.Cmplx1

/-!
NEXUS-PIT — madde 13 (2): tek ortak noktalı algoritma (C) ve doğruluğu.

Madde 12'deki `pitDecide` çocuk noktalarını `σ_L + μ(σ_R − σ_L)` ile birleştiriyordu ve `μ`, `λ`
için sınır yoktu. Burada tek bir küresel nokta `σ : ℕ → ℕ` vardır:

* `σ = 0` ile başlanır; düğümler aşağıdan yukarı (önce sol, sonra sağ) işlenir.
* `Ps`: o ana kadar işlenmiş, korunan (σ'da sıfırdan farklı tutulan) alt formüllerin listesi.
* Her yaprak ve kapı düğümünde (`gate2`) katlanmış düğüm `v`, `hitList2` noktalarında `σ + h`'de
  sınanır. Hepsinde sıfırsa `v ≡ 0` (`pit_criterion`) ve `v` yerine `const 0` gelir.
* Değilse ilk tanık `h` ile `σ + t·h` doğrusu taranır, `t ∈ {0, …, B}`,
  `B = ∑_{H ∈ Ps ++ [v]} (H'nin değişken yaprak sayısı)`. `t = 0`'da eski korunanlar,
  `t = 1`'de `v` sıfırdan farklıdır; çarpım polinomunun `t`'deki derecesi `≤ B` olduğundan
  `{0..B}` içinde uygun `t` vardır (`exists_good_param_le`). `σ ← σ + t·h`.

* `pitDecide2_correct`: `pitDecide2 F = true ↔ F.toPoly = 0` (karakteristik 0 cisim).

Taramanın `B ≤ s²` olduğu, en çok `s` güncelleme yapıldığı ve koordinatların `≤ k·s³` kaldığı
`Cmplx3.lean`'de kanıtlanır.
-/

namespace NexusPit

namespace Formula

open MvPolynomial

section Degree

variable {K : Type*} [Field K]

/-- Değişken yaprak sayısı (toplam derece için sınır). -/
def nLeaves (G : Formula K) : ℕ := G.leafList.length

omit [Field K] in
theorem nLeaves_add (α β : K) (L R : Formula K) :
    nLeaves (add α β L R) = nLeaves L + nLeaves R := by
  simp [nLeaves, leafList]

omit [Field K] in
theorem nLeaves_mul (α β : K) (L R : Formula K) :
    nLeaves (mul α β L R) = nLeaves L + nLeaves R := by
  simp [nLeaves, leafList]

/-- Doğruya kısıtlanınca toplam derece değişken yaprak sayısını aşmaz. -/
theorem totalDegree_line_le (a d : ℕ → K) : ∀ G : Formula K,
    (aeval (fun j => C (a j) + C (d j) * X 0) G.toPoly).totalDegree ≤ nLeaves G
  | leaf i a' b => by
      simp only [toPoly, map_add, map_mul, aeval_C, aeval_X, algebraMap_eq, nLeaves, leafList,
        List.length_singleton]
      refine le_trans (totalDegree_add _ _) (max_le ?_ (by rw [totalDegree_C]; omega))
      refine le_trans (totalDegree_mul _ _) ?_
      rw [totalDegree_C, zero_add]
      refine le_trans (totalDegree_add _ _) (max_le (by rw [totalDegree_C]; omega) ?_)
      refine le_trans (totalDegree_mul _ _) ?_
      rw [totalDegree_C, totalDegree_X]
  | const c => by
      simp only [toPoly, aeval_C, algebraMap_eq, totalDegree_C]
      exact Nat.zero_le _
  | add α β L R => by
      have hL := totalDegree_line_le a d L
      have hR := totalDegree_line_le a d R
      simp only [toPoly, map_add, map_mul, aeval_C, algebraMap_eq]
      rw [nLeaves_add]
      refine le_trans (totalDegree_add _ _) (max_le ?_ (by rw [totalDegree_C]; omega))
      refine le_trans (totalDegree_mul _ _) ?_
      rw [totalDegree_C, zero_add]
      refine le_trans (totalDegree_add _ _) (max_le ?_ ?_) <;> omega
  | mul α β L R => by
      have hL := totalDegree_line_le a d L
      have hR := totalDegree_line_le a d R
      simp only [toPoly, map_add, map_mul, aeval_C, algebraMap_eq]
      rw [nLeaves_mul]
      refine le_trans (totalDegree_add _ _) (max_le ?_ (by rw [totalDegree_C]; omega))
      refine le_trans (totalDegree_mul _ _) ?_
      rw [totalDegree_C, zero_add]
      refine le_trans (totalDegree_mul _ _) ?_
      omega

theorem sum_map_le {ι : Type*} (f g : ι → ℕ) (h : ∀ x, f x ≤ g x) :
    ∀ l : List ι, (l.map f).sum ≤ (l.map g).sum
  | [] => le_rfl
  | x :: l => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x) (sum_map_le f g h l)

/-- **Sınırlı parametre seçimi.** Her formül doğrunun bir noktasında sıfırdan farklıysa,
hepsinin aynı anda sıfırdan farklı olduğu bir `n ≤ ∑ nLeaves` vardır. -/
theorem exists_good_param_le [CharZero K] (a d : ℕ → K) (Gs : List (Formula K))
    (hG : ∀ G ∈ Gs, ∃ t0 : K, evalF (fun j => a j + t0 * d j) G ≠ 0) :
    ∃ n : ℕ, n ≤ (Gs.map nLeaves).sum ∧
      ∀ G ∈ Gs, evalF (fun j => a j + (n : K) * d j) G ≠ 0 := by
  classical
  let q : Formula K → MvPolynomial ℕ K :=
    fun G => aeval (fun j => C (a j) + C (d j) * X 0) G.toPoly
  have hq : ∀ G ∈ Gs, q G ≠ 0 := by
    intro G hGm h0
    obtain ⟨t0, ht0⟩ := hG G hGm
    apply ht0
    rw [evalF_eq]
    have := congrArg (eval (fun _ => t0)) h0
    rw [eval_aeval_line, map_zero] at this
    exact this
  set Q := (Gs.map q).prod with hQ
  have hQ0 : Q ≠ 0 := by
    rw [hQ]
    apply List.prod_ne_zero
    intro h
    obtain ⟨G, hGm, hG0⟩ := List.mem_map.mp h
    exact hq G hGm hG0
  have hQs : Q ∈ supported K ({0} : Set ℕ) := by
    rw [hQ]
    apply Subalgebra.list_prod_mem
    intro x hx
    obtain ⟨G, _, rfl⟩ := List.mem_map.mp hx
    exact aeval_line_supported a d _
  have hv : Q.vars ⊆ {0} := by
    intro i hi
    have := (mem_supported.mp hQs) (Finset.mem_coe.mpr hi)
    simpa using this
  have hdeg : Q.totalDegree ≤ (Gs.map nLeaves).sum := by
    rw [hQ]
    refine le_trans (totalDegree_list_prod _) ?_
    rw [List.map_map]
    exact sum_map_le _ _ (fun G => totalDegree_line_le a d G) Gs
  obtain ⟨y, hy1, _, hy3⟩ := exists_grid_nonzero Q {0} (Gs.map nLeaves).sum hv
    (fun i => le_trans (degreeOf_le_totalDegree Q i) hdeg) hQ0
  obtain ⟨n, hnB, hn⟩ := hy1 0
  refine ⟨n, hnB, fun G hGm => ?_⟩
  intro h0
  apply hy3
  rw [hQ, map_list_prod]
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨q G, List.mem_map.mpr ⟨G, hGm, rfl⟩, ?_⟩
  change eval y (q G) = 0
  rw [eval_aeval_line, ← evalF_eq, hn]
  exact h0

end Degree

section Vars

variable {K : Type*}

theorem mem_leafVars' {F : Formula K} {j : ℕ} : j ∈ F.leafVars ↔ j ∈ F.leafList.map Prod.snd := by
  classical
  simp only [leafVars, List.mem_toFinset]

theorem mem_leafVars_add {α β : K} {L R : Formula K} {j : ℕ} :
    j ∈ (add α β L R).leafVars ↔ j ∈ L.leafVars ∨ j ∈ R.leafVars := by
  simp only [mem_leafVars', leafList, List.map_append, List.map_map, List.mem_append]
  rfl

theorem mem_leafVars_mul {α β : K} {L R : Formula K} {j : ℕ} :
    j ∈ (mul α β L R).leafVars ↔ j ∈ L.leafVars ∨ j ∈ R.leafVars := by
  simp only [mem_leafVars', leafList, List.map_append, List.map_map, List.mem_append]
  rfl

theorem not_mem_leafVars_const {c : K} {j : ℕ} : j ∉ (const c).leafVars := by
  simp [mem_leafVars', leafList]

theorem mem_leafVars_affineApply [Field K] {a b : K} {G : Formula K} {j : ℕ} :
    j ∈ (affineApply a b G).leafVars ↔ j ∈ G.leafVars := by
  simp only [mem_leafVars', leafList_affineApply]

theorem mem_leafVars_combineAdd [Field K] {α β : K} {L R : Formula K} {j : ℕ}
    (h : j ∈ (combineAdd α β L R).leafVars) : j ∈ L.leafVars ∨ j ∈ R.leafVars := by
  cases L <;> cases R <;>
    simp_all [combineAdd, mem_leafVars_affineApply, mem_leafVars_add, not_mem_leafVars_const]

theorem mem_leafVars_combineMul [Field K] {α β : K} {L R : Formula K} {j : ℕ}
    (h : j ∈ (combineMul α β L R).leafVars) : j ∈ L.leafVars ∨ j ∈ R.leafVars := by
  cases L <;> cases R <;>
    simp_all [combineMul, mem_leafVars_affineApply, mem_leafVars_mul, not_mem_leafVars_const]

end Vars

section Algo2

variable {K : Type*} [Field K] [DecidableEq K]

/-- Doğal sayı koordinatlı noktada değer. -/
def evalAt (x : ℕ → ℕ) (G : Formula K) : K := evalF (fun j => (x j : K)) G

/-- Tarama sınırı: `∑ nLeaves`. -/
def scanBound (Ps : List (Formula K)) : ℕ := (Ps.map nLeaves).sum

/-- **Ortak nokta adımı.** `v`'yi `σ + h` vuruş noktalarında sınar; sıfır değilse
`σ + t·h` doğrusunda `Ps ++ [v]`'nin hepsinin sıfırdan farklı olduğu ilk `t ≤ B`'yi seçer. -/
def gate2 (k N : ℕ) (V : List ℕ) (v : Formula K) (σ : ℕ → ℕ) (Ps : List (Formula K)) :
    Formula K × (ℕ → ℕ) :=
  match (hitList2 k N V).find? (fun h => decide (evalAt (fun j => h j + σ j) v ≠ 0)) with
  | none => (const 0, σ)
  | some h =>
      match (List.range (scanBound (Ps ++ [v]) + 1)).find?
          (fun t => (Ps ++ [v]).all (fun H => decide (evalAt (fun j => σ j + t * h j) H ≠ 0)))
        with
      | none => (v, σ)
      | some t => (v, fun j => σ j + t * h j)

/-- **Aşağıdan yukarı, tek ortak nokta.** `(G', σ')` döner. -/
def prep2 (k N : ℕ) (V : List ℕ) :
    Formula K → (ℕ → ℕ) → List (Formula K) → Formula K × (ℕ → ℕ)
  | const c, σ, _ => (const c, σ)
  | leaf i a b, σ, Ps => gate2 k N V (leaf i a b) σ Ps
  | add α β L R, σ, Ps =>
      let rL := prep2 k N V L σ Ps
      let rR := prep2 k N V R rL.snd (Ps ++ protect rL.fst)
      gate2 k N V (combineAdd α β rL.fst rR.fst) rR.snd (Ps ++ protect rL.fst ++ protect rR.fst)
  | mul α β L R, σ, Ps =>
      let rL := prep2 k N V L σ Ps
      let rR := prep2 k N V R rL.snd (Ps ++ protect rL.fst)
      gate2 k N V (combineMul α β rL.fst rR.fst) rR.snd (Ps ++ protect rL.fst ++ protect rR.fst)

/-- Formülün değişkenleri, sıralı. -/
def varList (F : Formula K) : List ℕ := F.leafVars.sort (· ≤ ·)

/-- **Deterministik white-box PIT, tek ortak noktalı sürüm.** `k = maxReads F`,
`N = min (NK k) (n+1)` doygun hesapla. -/
def pitDecide2 (F : Formula K) : Bool :=
  match (prep2 (maxReads F) (neff (maxReads F) (varList F).length) (varList F) F
      (fun _ => 0) []).fst with
  | const c => decide (c = 0)
  | _ => false

theorem gate2_spec [CharZero K] (k N : ℕ) (V : List ℕ) (v : Formula K) (σ : ℕ → ℕ)
    (Ps : List (Formula K)) (hk : v.ReadK k) (hV : ∀ j ∈ v.leafVars, j ∈ V) (hVn : V.Nodup)
    (hN : ∀ j ≤ V.length, j < NK k → j < N) (hP : ∀ H ∈ Ps, evalAt σ H ≠ 0)
    (hsub : ∀ H ∈ v.properSubs, H ∈ Ps) :
    ((gate2 k N V v σ Ps).fst = const 0 ∧ v.toPoly = 0 ∧ (gate2 k N V v σ Ps).snd = σ) ∨
    ((gate2 k N V v σ Ps).fst = v ∧ v.toPoly ≠ 0 ∧
      ∀ H ∈ Ps ++ [v], evalAt (gate2 k N V v σ Ps).snd H ≠ 0) := by
  rcases hf : (hitList2 k N V).find? (fun h => decide (evalAt (fun j => h j + σ j) v ≠ 0))
    with _ | h
  · left
    simp only [gate2, hf]
    refine ⟨trivial, ?_, trivial⟩
    have hall := List.find?_eq_none.mp hf
    have hσ : ∀ G ∈ v.properSubs, eval (fun j => (σ j : K)) G.toPoly ≠ 0 := fun G hG => by
      rw [← evalF_eq]
      exact hP G (hsub G hG)
    apply (pit_criterion v k hk (fun j => (σ j : K)) hσ).mpr
    intro x hx ⟨T, hT, hTV, hx0⟩
    choose f hf1 hf2 using hx
    have hzero : ∀ i, f i ≠ 0 → i ∈ T := by
      intro i hi
      by_contra hiT
      apply hi
      have := hx0 i hiT
      rw [hf2] at this
      exact_mod_cast this
    have hmem : f ∈ hitList2 k N V := by
      apply mem_hitList2 k N V f hf1 (fun i hi => hV i (hTV (hzero i hi)))
      apply hN _ (List.length_filter_le _ _)
      have hnd : (V.filter (fun i => f i ≠ 0)).Nodup := hVn.filter _
      refine lt_of_le_of_lt ?_ hT
      rw [← List.toFinset_card_of_nodup hnd]
      apply Finset.card_le_card
      intro i hi
      rw [List.mem_toFinset, List.mem_filter] at hi
      exact hzero i (by simpa using hi.2)
    have h0 := hall f hmem
    simp only [decide_eq_true_eq, not_not] at h0
    rw [← evalF_eq]
    have e : (fun j => x j + (σ j : K)) = (fun j => ((f j + σ j : ℕ) : K)) := by
      funext j
      rw [hf2]
      push_cast
      ring
    rw [e]
    exact h0
  · have hh : evalAt (fun j => h j + σ j) v ≠ 0 := by
      have := List.find?_some hf
      simpa using this
    have hpos : v.toPoly ≠ 0 := fun h0 => hh (by rw [evalAt, evalF_eq, h0, map_zero])
    obtain ⟨n, hnB, hn⟩ := exists_good_param_le (fun j => (σ j : K)) (fun j => (h j : K))
      (Ps ++ [v]) (by
        intro H hH
        rcases List.mem_append.mp hH with hH | hH
        · exact ⟨0, by simpa [evalAt] using hP H hH⟩
        · rw [List.mem_singleton] at hH
          subst hH
          refine ⟨1, ?_⟩
          have e : (fun j => (σ j : K) + 1 * (h j : K)) = (fun j => ((h j + σ j : ℕ) : K)) := by
            funext j
            push_cast
            ring
          rw [e]
          exact hh)
    have hgood : ∀ H ∈ Ps ++ [v], evalAt (fun j => σ j + n * h j) H ≠ 0 := by
      intro H hH
      have e : (fun j => ((σ j + n * h j : ℕ) : K)) =
          (fun j => (σ j : K) + (n : K) * (h j : K)) := by
        funext j
        push_cast
        ring
      unfold evalAt
      rw [e]
      exact hn H hH
    rcases ht : (List.range (scanBound (Ps ++ [v]) + 1)).find?
        (fun t => (Ps ++ [v]).all (fun H => decide (evalAt (fun j => σ j + t * h j) H ≠ 0)))
      with _ | t
    · exfalso
      have := List.find?_eq_none.mp ht n (List.mem_range.mpr (by unfold scanBound; omega))
      apply this
      rw [List.all_eq_true]
      intro H hH
      simpa using hgood H hH
    · right
      simp only [gate2, hf, ht]
      refine ⟨trivial, hpos, ?_⟩
      have := List.find?_some ht
      rw [List.all_eq_true] at this
      intro H hH
      simpa using this H hH

/-- Algoritmanın değişmezi. -/
structure Inv2 (G : Formula K) (Ps : List (Formula K)) (r : Formula K × (ℕ → ℕ)) : Prop where
  poly : r.fst.toPoly = G.toPoly
  reads : ∀ i, r.fst.reads i ≤ G.reads i
  vars : ∀ j ∈ r.fst.leafVars, j ∈ G.leafVars
  prot : ∀ H ∈ Ps ++ protect r.fst, evalAt r.snd H ≠ 0
  zero : r.fst.toPoly = 0 → r.fst = const 0

theorem inv2_of_gate {k N : ℕ} {V : List ℕ} {G v : Formula K} {σ : ℕ → ℕ}
    {Ps Qs : List (Formula K)} (hpoly : v.toPoly = G.toPoly)
    (hreads : ∀ i, v.reads i ≤ G.reads i) (hvars : ∀ j ∈ v.leafVars, j ∈ G.leafVars)
    (hQ : ∀ H ∈ Qs, evalAt σ H ≠ 0) (hPQ : ∀ H ∈ Ps, H ∈ Qs)
    (hsub : ∀ H ∈ v.properSubs, H ∈ Qs)
    (hg : ((gate2 k N V v σ Qs).fst = const 0 ∧ v.toPoly = 0 ∧ (gate2 k N V v σ Qs).snd = σ) ∨
      ((gate2 k N V v σ Qs).fst = v ∧ v.toPoly ≠ 0 ∧
        ∀ H ∈ Qs ++ [v], evalAt (gate2 k N V v σ Qs).snd H ≠ 0)) :
    Inv2 G Ps (gate2 k N V v σ Qs) := by
  generalize gate2 k N V v σ Qs = r at hg ⊢
  obtain ⟨G', σ'⟩ := r
  simp only at hg
  rcases hg with ⟨rfl, h0, rfl⟩ | ⟨rfl, h0, hall⟩
  · refine ⟨?_, fun i => by simp [reads], fun j hj => absurd hj not_mem_leafVars_const, ?_,
      fun _ => rfl⟩
    · change (const (0 : K)).toPoly = G.toPoly
      rw [← hpoly, h0]
      simp [toPoly]
    · intro H hH
      simp only [protect, List.append_nil] at hH
      exact hQ H (hPQ H hH)
  · refine ⟨hpoly, hreads, hvars, ?_, fun hz => absurd hz h0⟩
    intro H hH
    rcases List.mem_append.mp hH with hH | hH
    · exact hall H (List.mem_append_left _ (hPQ H hH))
    · rcases mem_protect hH with rfl | hH'
      · exact hall H (List.mem_append_right _ (List.mem_singleton_self _))
      · exact hall H (List.mem_append_left _ (hsub H hH'))

/-- **Değişmez korunur.** -/
theorem prep2_spec [CharZero K] (k N : ℕ) (V : List ℕ) (hVn : V.Nodup)
    (hN : ∀ j ≤ V.length, j < NK k → j < N) :
    ∀ (G : Formula K) (σ : ℕ → ℕ) (Ps : List (Formula K)), G.ReadK k →
      (∀ j ∈ G.leafVars, j ∈ V) → (∀ H ∈ Ps, evalAt σ H ≠ 0) →
      Inv2 G Ps (prep2 k N V G σ Ps)
  | const c, σ, Ps, _, _, hP => by
      refine ⟨rfl, fun i => le_rfl, fun j hj => hj, ?_, ?_⟩
      · intro H hH
        simp only [prep2, protect, List.append_nil] at hH
        exact hP H hH
      · intro hz
        simp only [prep2, toPoly, C_eq_zero] at hz
        simp [prep2, hz]
  | leaf i a b, σ, Ps, hk, hV, hP => by
      simp only [prep2]
      exact inv2_of_gate rfl (fun _ => le_rfl) (fun _ hj => hj) hP (fun _ h => h)
        (by simp [properSubs])
        (gate2_spec k N V _ σ Ps hk hV hVn hN hP (by simp [properSubs]))
  | add α β L R, σ, Ps, hk, hV, hP => by
      have hVL : ∀ j ∈ L.leafVars, j ∈ V := fun j hj => hV j (mem_leafVars_add.mpr (Or.inl hj))
      have hVR : ∀ j ∈ R.leafVars, j ∈ V := fun j hj => hV j (mem_leafVars_add.mpr (Or.inr hj))
      have IL := prep2_spec k N V hVn hN L σ Ps (readK_add_left hk) hVL hP
      have IR := prep2_spec k N V hVn hN R (prep2 k N V L σ Ps).snd
        (Ps ++ protect (prep2 k N V L σ Ps).fst) (readK_add_right hk) hVR IL.prot
      simp only [prep2]
      generalize prep2 k N V L σ Ps = rL at IL IR ⊢
      generalize prep2 k N V R rL.snd (Ps ++ protect rL.fst) = rR at IR ⊢
      have hreads : ∀ i, (combineAdd α β rL.fst rR.fst).reads i ≤ (add α β L R).reads i :=
        fun i => le_trans (reads_combineAdd α β _ _ i)
          (Nat.add_le_add (IL.reads i) (IR.reads i))
      have hvars : ∀ j ∈ (combineAdd α β rL.fst rR.fst).leafVars, j ∈ (add α β L R).leafVars := by
        intro j hj
        rcases mem_leafVars_combineAdd hj with h | h
        · exact mem_leafVars_add.mpr (Or.inl (IL.vars j h))
        · exact mem_leafVars_add.mpr (Or.inr (IR.vars j h))
      have hsub : ∀ H ∈ (combineAdd α β rL.fst rR.fst).properSubs,
          H ∈ Ps ++ protect rL.fst ++ protect rR.fst := by
        intro H hH
        rcases List.mem_append.mp (properSubs_combineAdd α β _ _ H hH) with h | h
        · exact List.mem_append_left _ (List.mem_append_right _ h)
        · exact List.mem_append_right _ h
      have hpoly : (combineAdd α β rL.fst rR.fst).toPoly = (add α β L R).toPoly := by
        rw [toPoly_combineAdd, IL.poly, IR.poly]
        rfl
      exact inv2_of_gate hpoly hreads hvars IR.prot
        (fun H h => List.mem_append_left _ (List.mem_append_left _ h)) hsub
        (gate2_spec k N V _ _ _ (fun i => le_trans (hreads i) (hk i))
          (fun j hj => hV j (hvars j hj)) hVn hN IR.prot hsub)
  | mul α β L R, σ, Ps, hk, hV, hP => by
      have hVL : ∀ j ∈ L.leafVars, j ∈ V := fun j hj => hV j (mem_leafVars_mul.mpr (Or.inl hj))
      have hVR : ∀ j ∈ R.leafVars, j ∈ V := fun j hj => hV j (mem_leafVars_mul.mpr (Or.inr hj))
      have IL := prep2_spec k N V hVn hN L σ Ps (readK_mul_left hk) hVL hP
      have IR := prep2_spec k N V hVn hN R (prep2 k N V L σ Ps).snd
        (Ps ++ protect (prep2 k N V L σ Ps).fst) (readK_mul_right hk) hVR IL.prot
      simp only [prep2]
      generalize prep2 k N V L σ Ps = rL at IL IR ⊢
      generalize prep2 k N V R rL.snd (Ps ++ protect rL.fst) = rR at IR ⊢
      have hreads : ∀ i, (combineMul α β rL.fst rR.fst).reads i ≤ (mul α β L R).reads i :=
        fun i => le_trans (reads_combineMul α β _ _ i)
          (Nat.add_le_add (IL.reads i) (IR.reads i))
      have hvars : ∀ j ∈ (combineMul α β rL.fst rR.fst).leafVars, j ∈ (mul α β L R).leafVars := by
        intro j hj
        rcases mem_leafVars_combineMul hj with h | h
        · exact mem_leafVars_mul.mpr (Or.inl (IL.vars j h))
        · exact mem_leafVars_mul.mpr (Or.inr (IR.vars j h))
      have hsub : ∀ H ∈ (combineMul α β rL.fst rR.fst).properSubs,
          H ∈ Ps ++ protect rL.fst ++ protect rR.fst := by
        intro H hH
        rcases List.mem_append.mp (properSubs_combineMul α β _ _ H hH) with h | h
        · exact List.mem_append_left _ (List.mem_append_right _ h)
        · exact List.mem_append_right _ h
      have hpoly : (combineMul α β rL.fst rR.fst).toPoly = (mul α β L R).toPoly := by
        rw [toPoly_combineMul, IL.poly, IR.poly]
        rfl
      exact inv2_of_gate hpoly hreads hvars IR.prot
        (fun H h => List.mem_append_left _ (List.mem_append_left _ h)) hsub
        (gate2_spec k N V _ _ _ (fun i => le_trans (hreads i) (hk i))
          (fun j hj => hV j (hvars j hj)) hVn hN IR.prot hsub)

omit [Field K] [DecidableEq K] in
theorem mem_varList {F : Formula K} {j : ℕ} : j ∈ varList F ↔ j ∈ F.leafVars := by
  unfold varList
  exact Finset.mem_sort _

omit [Field K] [DecidableEq K] in
theorem varList_nodup (F : Formula K) : (varList F).Nodup := Finset.sort_nodup _ _

/-- **Yeni algoritmanın doğruluğu (C).** -/
theorem pitDecide2_correct [CharZero K] (F : Formula K) :
    pitDecide2 F = true ↔ F.toPoly = 0 := by
  have I := prep2_spec (maxReads F) (neff (maxReads F) (varList F).length) (varList F)
    (varList_nodup F) (fun j hj h => (lt_neff_iff hj).mpr h) F (fun _ => 0) []
    (readK_maxReads F) (fun j hj => mem_varList.mpr hj) (by simp)
  unfold pitDecide2
  generalize prep2 (maxReads F) (neff (maxReads F) (varList F).length) (varList F) F
    (fun _ => 0) [] = r at I
  obtain ⟨G, σ⟩ := r
  have hpoly := I.poly
  have hzero := I.zero
  dsimp only at hpoly hzero ⊢
  have key : F.toPoly = 0 → G = const 0 := fun hF => hzero (by rw [hpoly]; exact hF)
  cases G with
  | const c =>
    simp only [decide_eq_true_eq]
    constructor
    · intro hc
      rw [← hpoly, hc]
      simp [toPoly]
    · intro hF
      have := key hF
      simp only [const.injEq] at this
      exact this
  | leaf i a b =>
    simp only [Bool.false_eq_true, false_iff]
    intro hF
    exact absurd (key hF) (by simp)
  | add α β L R =>
    simp only [Bool.false_eq_true, false_iff]
    intro hF
    exact absurd (key hF) (by simp)
  | mul α β L R =>
    simp only [Bool.false_eq_true, false_iff]
    intro hF
    exact absurd (key hF) (by simp)

end Algo2

end Formula

end NexusPit
