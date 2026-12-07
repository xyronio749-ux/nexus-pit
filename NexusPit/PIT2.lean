import NexusPit.PIT1

/-!
NEXUS-PIT — madde 12 (2): algoritmanın yapı taşları.

* `evalF`: hesaplanabilir değerlendirme; `evalF_eq`: polinomun değeriyle aynı.
* `affineApply`, `combineAdd`, `combineMul`: sabit çocukları afin olarak ebeveyne katlama
  (sıfır alt formül temizliği; β sabit terimi korunur). Polinom değişmez, okuma artmaz.
* `protect`: bir düğümde σ'da sıfırdan farklı tutulacak alt formüller.
* `exists_good_param`: sonlu çok formül her biri `a + t₀·d` doğrusunun bir noktasında sıfır
  değilse, hepsinin aynı anda sıfır olmadığı bir `t ∈ ℕ` vardır (ızgara lemmasıyla).
* `hitList`: hesaplanabilir vuruş listesi; `mem_hitList_of_grid`: ızgaradaki her vuruş noktası
  listededir.
-/

namespace NexusPit

namespace Formula

open MvPolynomial

section Eval

variable {K : Type*} [Field K]

/-- Hesaplanabilir değerlendirme. -/
def evalF (x : ℕ → K) : Formula K → K
  | leaf i a b => a * x i + b
  | const c => c
  | add α β L R => α * (evalF x L + evalF x R) + β
  | mul α β L R => α * (evalF x L * evalF x R) + β

theorem evalF_eq (x : ℕ → K) : ∀ F : Formula K, evalF x F = eval x F.toPoly
  | leaf i a b => by simp [evalF, toPoly]
  | const c => by simp [evalF, toPoly]
  | add α β L R => by simp [evalF, toPoly, evalF_eq x L, evalF_eq x R]
  | mul α β L R => by simp [evalF, toPoly, evalF_eq x L, evalF_eq x R]

/-- Afin dönüşümü (`a·G + b`) kökün katsayılarına katlar. -/
def affineApply (a b : K) : Formula K → Formula K
  | leaf i a' b' => leaf i (a * a') (a * b' + b)
  | const c => const (a * c + b)
  | add α β L R => add (a * α) (a * β + b) L R
  | mul α β L R => mul (a * α) (a * β + b) L R

theorem toPoly_affineApply (a b : K) (G : Formula K) :
    (affineApply a b G).toPoly = C a * G.toPoly + C b := by
  cases G <;> simp [affineApply, toPoly] <;> ring

theorem reads_affineApply (a b : K) (G : Formula K) (i : ℕ) :
    (affineApply a b G).reads i = G.reads i := by
  cases G <;> rfl

theorem properSubs_affineApply (a b : K) (G : Formula K) :
    (affineApply a b G).properSubs = G.properSubs := by
  cases G <;> rfl

theorem leafList_affineApply (a b : K) (G : Formula K) :
    (affineApply a b G).leafList = G.leafList := by
  cases G <;> rfl

/-- Toplama kapısı, sabit çocuklar katlanmış. -/
def combineAdd (α β : K) : Formula K → Formula K → Formula K
  | const c, const d => const (α * (c + d) + β)
  | const c, R => affineApply α (α * c + β) R
  | L, const d => affineApply α (α * d + β) L
  | L, R => add α β L R

/-- Çarpma kapısı, sabit çocuklar katlanmış. -/
def combineMul (α β : K) : Formula K → Formula K → Formula K
  | const c, const d => const (α * (c * d) + β)
  | const c, R => affineApply (α * c) β R
  | L, const d => affineApply (α * d) β L
  | L, R => mul α β L R

theorem toPoly_combineAdd (α β : K) (L R : Formula K) :
    (combineAdd α β L R).toPoly = C α * (L.toPoly + R.toPoly) + C β := by
  cases L <;> cases R <;> simp [combineAdd, toPoly, toPoly_affineApply] <;> ring

theorem toPoly_combineMul (α β : K) (L R : Formula K) :
    (combineMul α β L R).toPoly = C α * (L.toPoly * R.toPoly) + C β := by
  cases L <;> cases R <;> simp [combineMul, toPoly, toPoly_affineApply] <;> ring

theorem reads_combineAdd (α β : K) (L R : Formula K) (i : ℕ) :
    (combineAdd α β L R).reads i ≤ L.reads i + R.reads i := by
  cases L <;> cases R <;> simp [combineAdd, reads, reads_affineApply]

theorem reads_combineMul (α β : K) (L R : Formula K) (i : ℕ) :
    (combineMul α β L R).reads i ≤ L.reads i + R.reads i := by
  cases L <;> cases R <;> simp [combineMul, reads, reads_affineApply]

/-- Korunacak alt formüller: sabit düğümde hiçbiri, değilse hepsi (kendisi dahil). -/
def protect : Formula K → List (Formula K)
  | const _ => []
  | G => G.subs

theorem properSubs_combineAdd (α β : K) (L R : Formula K) :
    ∀ H ∈ (combineAdd α β L R).properSubs, H ∈ protect L ++ protect R := by
  intro H hH
  cases L <;> cases R <;> simp only [combineAdd, properSubs_affineApply] at hH <;>
    simp_all [properSubs, protect, subs]

theorem properSubs_combineMul (α β : K) (L R : Formula K) :
    ∀ H ∈ (combineMul α β L R).properSubs, H ∈ protect L ++ protect R := by
  intro H hH
  cases L <;> cases R <;> simp only [combineMul, properSubs_affineApply] at hH <;>
    simp_all [properSubs, protect, subs]

end Eval

section Param

variable {K : Type*} [Field K]

theorem eval_aeval_line (a d : ℕ → K) (y : ℕ → K) (p : MvPolynomial ℕ K) :
    eval y (aeval (fun j => C (a j) + C (d j) * X 0) p) = eval (fun j => a j + y 0 * d j) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, hp, map_add, eval_C, eval_X]
    ring

theorem aeval_line_supported (a d : ℕ → K) (p : MvPolynomial ℕ K) :
    aeval (fun j => C (a j) + C (d j) * X 0) p ∈ supported K ({0} : Set ℕ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using C_mem_supported c ({0} : Set ℕ)
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p n hp =>
    rw [map_mul, aeval_X]
    refine Subalgebra.mul_mem _ hp (Subalgebra.add_mem _ (C_mem_supported _ _) ?_)
    exact Subalgebra.mul_mem _ (C_mem_supported _ _) (X_mem_supported.mpr (Set.mem_singleton 0))

/-- **Parametre seçimi.** -/
theorem exists_good_param [CharZero K] (a d : ℕ → K) (Gs : List (Formula K))
    (hG : ∀ G ∈ Gs, ∃ t0 : K, evalF (fun j => a j + t0 * d j) G ≠ 0) :
    ∃ n : ℕ, ∀ G ∈ Gs, evalF (fun j => a j + (n : K) * d j) G ≠ 0 := by
  classical
  let q : Formula K → MvPolynomial ℕ K := fun G => aeval (fun j => C (a j) + C (d j) * X 0) G.toPoly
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
  obtain ⟨y, hy1, _, hy3⟩ := exists_grid_nonzero Q {0} Q.totalDegree hv
    (fun i => degreeOf_le_totalDegree Q i) hQ0
  obtain ⟨n, _, hn⟩ := hy1 0
  refine ⟨n, fun G hGm => ?_⟩
  intro h0
  apply hy3
  rw [hQ, map_list_prod]
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨q G, List.mem_map.mpr ⟨G, hGm, rfl⟩, ?_⟩
  change eval y (q G) = 0
  rw [eval_aeval_line, ← evalF_eq, hn]
  exact h0

end Param

section HitList

variable {K : Type*} [Field K]

/-- `{0, …, k}` değerli, uzunluğu `t` olan bütün listeler. -/
def vecs (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | t + 1 => (List.range (k + 1)).flatMap (fun a => (vecs k t).map (a :: ·))

/-- `T` konumlarında `vs` değerleri, başka yerde 0. -/
def ptOf (T vs : List ℕ) (j : ℕ) : K :=
  match (T.zip vs).lookup j with
  | some v => (v : K)
  | none => 0

/-- **Vuruş listesi.** `V`'nin uzunluğu `N`'den küçük alt listeleri üzerinde `{0, …, k}`
değerli noktalar. -/
def hitList (k N : ℕ) (V : List ℕ) : List (ℕ → K) :=
  (V.sublists.filter (fun T => decide (T.length < N))).flatMap
    (fun T => (vecs k T.length).map (ptOf T))

theorem mem_vecs (k : ℕ) : ∀ (t : ℕ) (vs : List ℕ), vs.length = t → (∀ v ∈ vs, v ≤ k) →
    vs ∈ vecs k t
  | 0, vs, h, _ => by
      rw [List.length_eq_zero_iff] at h
      simp [vecs, h]
  | t + 1, vs, h, hv => by
      obtain ⟨v, vs', rfl⟩ := List.exists_cons_of_length_eq_add_one h
      simp only [vecs, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨v, Nat.lt_succ_of_le (hv v List.mem_cons_self), vs',
        mem_vecs k t vs' (by simpa using h) (fun w hw => hv w (List.mem_cons_of_mem _ hw)), rfl⟩

theorem lookup_zip_map (f : ℕ → ℕ) (j : ℕ) : ∀ T : List ℕ,
    (T.zip (T.map f)).lookup j = if j ∈ T then some (f j) else none
  | [] => by simp
  | i :: T => by
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, List.mem_cons]
      by_cases hji : j = i
      · subst hji
        simp
      · have : (j == i) = false := by simpa using hji
        rw [this]
        simp only [hji, false_or]
        exact lookup_zip_map f j T

/-- **Izgaradaki her vuruş noktası listededir.** -/
theorem mem_hitList_of_grid (k N : ℕ) (V : List ℕ) (hV : V.Nodup) (x : ℕ → K)
    (hx : ∀ i, ∃ a ≤ k, x i = (a : K)) (T₀ : Finset ℕ) (hT : T₀.card < N)
    (hTV : ∀ i ∈ T₀, i ∈ V) (hx0 : ∀ i ∉ T₀, x i = 0) : x ∈ hitList k N V := by
  classical
  choose f hf1 hf2 using hx
  set T := V.filter (fun i => decide (i ∈ T₀)) with hTdef
  have hTsub : T.Sublist V := List.filter_sublist
  have hTnd : T.Nodup := hTsub.nodup hV
  have hTset : T.toFinset = T₀ := by
    ext i
    simp only [List.mem_toFinset, hTdef, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hTV i h, h⟩⟩
  have hlen : T.length = T₀.card := by
    rw [← hTset, List.toFinset_card_of_nodup hTnd]
  have hpt : ptOf T (T.map f) = x := by
    funext j
    simp only [ptOf, lookup_zip_map]
    by_cases hj : j ∈ T
    · simp [hj, hf2]
    · simp only [hj, ↓reduceIte]
      have : j ∉ T₀ := by
        intro h
        apply hj
        rw [← List.mem_toFinset, hTset]
        exact h
      exact (hx0 j this).symm
  simp only [hitList, List.mem_flatMap, List.mem_filter, List.mem_sublists, decide_eq_true_eq,
    List.mem_map]
  refine ⟨T, ⟨hTsub, by rw [hlen]; exact hT⟩, T.map f,
    mem_vecs k _ _ (by simp) (fun v hv => ?_), hpt⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  exact hf1 i

end HitList

end Formula

end NexusPit
