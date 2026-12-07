import NexusPit.Orig1

/-!
NEXUS-PIT — NX-094 (2): özgün ağacı değerlendiren algoritma ve doğruluğu.

Temizlenmiş formül KURULMAZ. Düğümler aşağıdan yukarı işlenir; her yaprak ve kapı `v` için
ÖZGÜN alt ağaç `v`, `pts` noktalarında `σ + h`'de değerlendirilir. Hepsi sıfırsa `v ≡ 0`.
Değilse `v` korunanlar listesine eklenir ve `σ + t·h` doğrusunda `t ≤ B` taranır.

Doğruluk ispatında temizlenmiş `procIn v` kullanılır: özalt formüllerinin değerleri özgün
sıfır olmayan düğümlerin değerleridir (`procIn_properSubs_corr`), bunlar korunanlar listesinde
olduğundan σ'da sıfır değildir; `pit_criterion` `procIn v`'ye uygulanır ve `procIn v` ile `v`
aynı polinomu hesaplar.

* `pitOrig n F`: değişkenleri `< n` olan formül için karar; `pitOrig_correct`.
-/

namespace NexusPit

namespace Formula

open MvPolynomial

section Orig

variable {K : Type*} [Field K] [DecidableEq K]

/-- Liste noktasında değer. -/
def evalL (xs : List ℕ) (G : Formula K) : K := evalAt (pt xs) G

/-- **Özgün düğüm adımı.** `none`: `v ≡ 0`; `some σ'`: sıfır değil, yeni nokta. -/
def gate3 (k b n : ℕ) (v : Formula K) (σ : List ℕ) (Ps : List (Formula K)) :
    Option (List ℕ) :=
  match (pts k n b).find? (fun h => decide (evalL (addP h σ) v ≠ 0)) with
  | none => none
  | some h =>
      match (List.range (scanBound (Ps ++ [v]) + 1)).find?
          (fun t => (Ps ++ [v]).all (fun H => decide (evalL (lineP σ h t) H ≠ 0))) with
      | none => some σ
      | some t => some (lineP σ h t)

/-- Algoritmanın durumu: ortak nokta, korunan (sıfır olmayan) düğümler, kök sıfır mı. -/
structure St (K : Type*) where
  /-- Ortak nokta. -/
  pt : List ℕ
  /-- Korunan düğümler. -/
  prot : List (Formula K)
  /-- Bu alt formül sıfır mı. -/
  zero : Bool

/-- **Aşağıdan yukarı, özgün ağaç.** -/
def prep3 (k b n : ℕ) : Formula K → List ℕ → List (Formula K) → St K
  | const c, σ, Ps => ⟨σ, Ps, decide (c = 0)⟩
  | leaf i a b', σ, Ps =>
      match gate3 k b n (leaf i a b') σ Ps with
      | none => ⟨σ, Ps, true⟩
      | some σ' => ⟨σ', Ps ++ [leaf i a b'], false⟩
  | add α β L R, σ, Ps =>
      let rL := prep3 k b n L σ Ps
      let rR := prep3 k b n R rL.pt rL.prot
      match gate3 k b n (add α β L R) rR.pt rR.prot with
      | none => ⟨rR.pt, rR.prot, true⟩
      | some σ' => ⟨σ', rR.prot ++ [add α β L R], false⟩
  | mul α β L R, σ, Ps =>
      let rL := prep3 k b n L σ Ps
      let rR := prep3 k b n R rL.pt rL.prot
      match gate3 k b n (mul α β L R) rR.pt rR.prot with
      | none => ⟨rR.pt, rR.prot, true⟩
      | some σ' => ⟨σ', rR.prot ++ [mul α β L R], false⟩

/-- **Özgün ağaçta PIT** (değişkenleri `< n`). -/
def pitOrig (n : ℕ) (F : Formula K) : Bool :=
  (prep3 (maxReads F) (neff (maxReads F) n - 1) n F (List.replicate n 0) []).zero

/-- Bütçe koşulu: `NK k`'dan küçük, `[0, n)` içindeki her destek `≤ b`. -/
def Budget (k b n : ℕ) : Prop :=
  ∀ T : Finset ℕ, T.card < NK k → (∀ j ∈ T, j < n) → T.card ≤ b

theorem budget_neff (k n : ℕ) : Budget k (neff k n - 1) n := by
  intro T hT hTn
  have h1 : T.card ≤ n := by
    have : T ⊆ Finset.range n := fun j hj => Finset.mem_range.mpr (hTn j hj)
    simpa using Finset.card_le_card this
  have h2 := (lt_neff_iff h1).mpr hT
  omega

omit [DecidableEq K] in
theorem evalL_eq (xs : List ℕ) (G : Formula K) :
    evalL xs G = eval (fun j => ((pt xs j : ℕ) : K)) G.toPoly := by
  unfold evalL evalAt
  rw [evalF_eq]

theorem gate3_spec [CharZero K] (k b n : ℕ) (v : Formula K) (σ : List ℕ)
    (Ps : List (Formula K)) (hk : v.ReadK k) (hV : ∀ j ∈ v.leafVars, j < n)
    (hσ : σ.length = n) (hb : Budget k b n) (hP : ∀ H ∈ Ps, evalL σ H ≠ 0)
    (hcov : ∀ u ∈ v.properSubs, u.toPoly ≠ 0 → NonConst u → u ∈ Ps) :
    (gate3 k b n v σ Ps = none ∧ v.toPoly = 0) ∨
    (∃ σ', gate3 k b n v σ Ps = some σ' ∧ v.toPoly ≠ 0 ∧ σ'.length = n ∧
      ∀ H ∈ Ps ++ [v], evalL σ' H ≠ 0) := by
  rcases hf : (pts k n b).find? (fun h => decide (evalL (addP h σ) v ≠ 0)) with _ | h
  · left
    refine ⟨by simp only [gate3, hf], ?_⟩
    have hall := List.find?_eq_none.mp hf
    rw [← toPoly_procIn]
    have hσw : ∀ G ∈ (procIn v).properSubs, eval (fun j => ((pt σ j : ℕ) : K)) G.toPoly ≠ 0 := by
      intro G hG
      obtain ⟨u, hu, hu1, hu2, hu3⟩ := procIn_properSubs_corr v G hG
      rw [← evalF_eq, hu3, evalF_eq, ← evalL_eq]
      exact hP u (hcov u hu hu1 hu2)
    apply (pit_criterion (procIn v) k (readK_procIn hk) _ hσw).mpr
    intro x hx ⟨T, hT, hTV, hx0⟩
    choose f hf1 hf2 using hx
    have hTn : ∀ j ∈ T, j < n := fun j hj => hV j (leafVars_procIn (hTV hj))
    have hzero : ∀ j, f j ≠ 0 → j ∈ T := by
      intro j hj
      by_contra hjT
      apply hj
      have := hx0 j hjT
      rw [hf2] at this
      exact_mod_cast this
    set hl := (List.range n).map f with hhl
    have hlen : hl.length = n := by simp [hhl]
    have hmem : hl ∈ pts k n b := by
      apply mem_pts k n b hl hlen
      · intro a ha
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
        exact hf1 j
      · apply le_trans _ (hb T hT hTn)
        rw [hhl, List.countP_map, List.countP_eq_length_filter]
        simp only [Function.comp_def]
        have hnd : ((List.range n).filter (fun j => decide (f j ≠ 0))).Nodup :=
          (List.nodup_range).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        apply Finset.card_le_card
        intro j hj
        rw [List.mem_toFinset, List.mem_filter] at hj
        exact hzero j (by simpa using hj.2)
    have h0 := hall hl hmem
    simp only [decide_eq_true_eq, not_not] at h0
    rw [toPoly_procIn, ← evalF_eq]
    have e : (fun j => x j + ((pt σ j : ℕ) : K)) = (fun j => ((pt (addP hl σ) j : ℕ) : K)) := by
      funext j
      rw [pt_addP hl σ (by rw [hlen, hσ])]
      by_cases hj : j < n
      · rw [hhl, pt_map_range f n j hj, hf2]
        push_cast
        ring
      · have hfj : f j = 0 := by
          by_contra hne
          exact hj (hTn j (hzero j hne))
        rw [pt_of_length_le (xs := hl) (by rw [hlen]; omega),
          pt_of_length_le (xs := σ) (by rw [hσ]; omega), hf2, hfj]
        simp
    rw [e]
    exact h0
  · have hh : evalL (addP h σ) v ≠ 0 := by
      have := List.find?_some hf
      simpa using this
    have hhm : h ∈ pts k n b := List.mem_of_find?_eq_some hf
    have hhl : h.length = n := length_of_mem_pts k n b h hhm
    have hpos : v.toPoly ≠ 0 := fun h0 => hh (by rw [evalL_eq, h0, map_zero])
    obtain ⟨t0, ht0B, ht0⟩ := exists_good_param_le (fun j => ((pt σ j : ℕ) : K))
      (fun j => ((pt h j : ℕ) : K)) (Ps ++ [v]) (by
        intro H hH
        rcases List.mem_append.mp hH with hH | hH
        · refine ⟨0, ?_⟩
          have := hP H hH
          simpa [evalL, evalAt] using this
        · rw [List.mem_singleton] at hH
          subst hH
          refine ⟨1, ?_⟩
          have e : (fun j => ((pt σ j : ℕ) : K) + 1 * ((pt h j : ℕ) : K)) =
              (fun j => ((pt (addP h σ) j : ℕ) : K)) := by
            funext j
            rw [pt_addP h σ (by rw [hhl, hσ])]
            push_cast
            ring
          rw [e]
          exact hh)
    have hgood : ∀ H ∈ Ps ++ [v], evalL (lineP σ h t0) H ≠ 0 := by
      intro H hH
      have e : (fun j => ((pt (lineP σ h t0) j : ℕ) : K)) =
          (fun j => ((pt σ j : ℕ) : K) + (t0 : K) * ((pt h j : ℕ) : K)) := by
        funext j
        rw [pt_lineP σ h t0 (by rw [hhl, hσ])]
        push_cast
        ring
      unfold evalL evalAt
      rw [e]
      exact ht0 H hH
    rcases ht : (List.range (scanBound (Ps ++ [v]) + 1)).find?
        (fun t => (Ps ++ [v]).all (fun H => decide (evalL (lineP σ h t) H ≠ 0))) with _ | t
    · exfalso
      have := List.find?_eq_none.mp ht t0 (List.mem_range.mpr (by unfold scanBound; omega))
      apply this
      rw [List.all_eq_true]
      intro H hH
      simpa using hgood H hH
    · right
      refine ⟨lineP σ h t, by simp only [gate3, hf, ht], hpos,
        by rw [length_lineP σ h t (by rw [hhl, hσ]), hσ], ?_⟩
      have := List.find?_some ht
      rw [List.all_eq_true] at this
      intro H hH
      simpa using this H hH

/-- Algoritmanın değişmezi. -/
structure Inv3 (n : ℕ) (G : Formula K) (Ps : List (Formula K)) (r : St K) : Prop where
  zero : r.zero = true ↔ G.toPoly = 0
  len : r.pt.length = n
  prot : ∀ H ∈ r.prot, evalL r.pt H ≠ 0
  ext : ∃ E, r.prot = Ps ++ E ∧ (∀ H ∈ E, H ∈ G.subs) ∧ E.length ≤ fsize G
  cov : ∀ u ∈ G.subs, u.toPoly ≠ 0 → NonConst u → u ∈ r.prot

theorem inv3_gate {k b n : ℕ} {G : Formula K} {σ : List ℕ} {Ps Qs : List (Formula K)}
    (hσ : σ.length = n) (hQ : ∀ H ∈ Qs, evalL σ H ≠ 0)
    (hext : ∃ E, Qs = Ps ++ E ∧ (∀ H ∈ E, H ∈ G.subs) ∧ E.length + 1 ≤ fsize G)
    (hcov : ∀ u ∈ G.properSubs, u.toPoly ≠ 0 → NonConst u → u ∈ Qs)
    (hg : (gate3 k b n G σ Qs = none ∧ G.toPoly = 0) ∨
      (∃ σ', gate3 k b n G σ Qs = some σ' ∧ G.toPoly ≠ 0 ∧ σ'.length = n ∧
        ∀ H ∈ Qs ++ [G], evalL σ' H ≠ 0)) :
    Inv3 n G Ps (match gate3 k b n G σ Qs with
      | none => ⟨σ, Qs, true⟩
      | some σ' => ⟨σ', Qs ++ [G], false⟩) := by
  obtain ⟨E, hE1, hE2, hE3⟩ := hext
  have hsubs : ∀ u ∈ G.subs, u ≠ G → u ∈ G.properSubs := by
    intro u hu hne
    cases G <;> simp_all [subs, properSubs]
  rcases hg with ⟨h1, h2⟩ | ⟨σ', h1, h2, h3, h4⟩
  · rw [h1]
    refine ⟨by simp [h2], hσ, hQ, ⟨E, hE1, hE2, by omega⟩, ?_⟩
    intro u hu hu1 hu2
    by_cases he : u = G
    · subst he
      exact absurd h2 hu1
    · exact hcov u (hsubs u hu he) hu1 hu2
  · rw [h1]
    refine ⟨by simp [h2], h3, h4, ⟨E ++ [G], by rw [hE1, List.append_assoc], ?_, by simp; omega⟩,
      ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with hH | hH
      · exact hE2 H hH
      · rw [List.mem_singleton] at hH
        subst hH
        exact mem_subs_self _
    · intro u hu hu1 hu2
      by_cases he : u = G
      · subst he
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ (hcov u (hsubs u hu he) hu1 hu2)

/-- **Değişmez korunur.** -/
theorem prep3_spec [CharZero K] (k b n : ℕ) (hb : Budget k b n) :
    ∀ (G : Formula K) (σ : List ℕ) (Ps : List (Formula K)), G.ReadK k →
      (∀ j ∈ G.leafVars, j < n) → σ.length = n → (∀ H ∈ Ps, evalL σ H ≠ 0) →
      Inv3 n G Ps (prep3 k b n G σ Ps)
  | const c, σ, Ps, _, _, hσ, hP => by
      refine ⟨?_, hσ, hP, ⟨[], by simp [prep3], by simp, by simp⟩, ?_⟩
      · simp [prep3, toPoly]
      · intro u hu _ hu2
        simp only [subs, List.mem_singleton] at hu
        exact absurd hu (hu2 c)
  | leaf i a b', σ, Ps, hk, hV, hσ, hP => by
      simp only [prep3]
      exact inv3_gate hσ hP ⟨[], by simp, by simp, by simp [fsize]⟩ (by simp [properSubs])
        (gate3_spec k b n _ σ Ps hk hV hσ hb hP (by simp [properSubs]))
  | add α β L R, σ, Ps, hk, hV, hσ, hP => by
      have hVL : ∀ j ∈ L.leafVars, j < n := fun j hj => hV j (mem_leafVars_add.mpr (Or.inl hj))
      have hVR : ∀ j ∈ R.leafVars, j < n := fun j hj => hV j (mem_leafVars_add.mpr (Or.inr hj))
      have IL := prep3_spec k b n hb L σ Ps (readK_add_left hk) hVL hσ hP
      have IR := prep3_spec k b n hb R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot
        (readK_add_right hk) hVR IL.len IL.prot
      simp only [prep3]
      generalize prep3 k b n L σ Ps = rL at IL IR ⊢
      generalize prep3 k b n R rL.pt rL.prot = rR at IR ⊢
      obtain ⟨EL, hEL1, hEL2, hEL3⟩ := IL.ext
      obtain ⟨ER, hER1, hER2, hER3⟩ := IR.ext
      have hcov : ∀ u ∈ (add α β L R).properSubs, u.toPoly ≠ 0 → NonConst u → u ∈ rR.prot := by
        intro u hu hu1 hu2
        simp only [properSubs, List.mem_append] at hu
        rcases hu with hu | hu
        · rw [hER1]
          exact List.mem_append_left _ (IL.cov u hu hu1 hu2)
        · exact IR.cov u hu hu1 hu2
      refine inv3_gate IR.len IR.prot ⟨EL ++ ER, by rw [hER1, hEL1, List.append_assoc], ?_, ?_⟩
        hcov (gate3_spec k b n _ _ _ hk hV IR.len hb IR.prot hcov)
      · intro H hH
        rcases List.mem_append.mp hH with hH | hH
        · simp [subs, hEL2 H hH]
        · simp [subs, hER2 H hH]
      · simp only [List.length_append, fsize]
        omega
  | mul α β L R, σ, Ps, hk, hV, hσ, hP => by
      have hVL : ∀ j ∈ L.leafVars, j < n := fun j hj => hV j (mem_leafVars_mul.mpr (Or.inl hj))
      have hVR : ∀ j ∈ R.leafVars, j < n := fun j hj => hV j (mem_leafVars_mul.mpr (Or.inr hj))
      have IL := prep3_spec k b n hb L σ Ps (readK_mul_left hk) hVL hσ hP
      have IR := prep3_spec k b n hb R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot
        (readK_mul_right hk) hVR IL.len IL.prot
      simp only [prep3]
      generalize prep3 k b n L σ Ps = rL at IL IR ⊢
      generalize prep3 k b n R rL.pt rL.prot = rR at IR ⊢
      obtain ⟨EL, hEL1, hEL2, hEL3⟩ := IL.ext
      obtain ⟨ER, hER1, hER2, hER3⟩ := IR.ext
      have hcov : ∀ u ∈ (mul α β L R).properSubs, u.toPoly ≠ 0 → NonConst u → u ∈ rR.prot := by
        intro u hu hu1 hu2
        simp only [properSubs, List.mem_append] at hu
        rcases hu with hu | hu
        · rw [hER1]
          exact List.mem_append_left _ (IL.cov u hu hu1 hu2)
        · exact IR.cov u hu hu1 hu2
      refine inv3_gate IR.len IR.prot ⟨EL ++ ER, by rw [hER1, hEL1, List.append_assoc], ?_, ?_⟩
        hcov (gate3_spec k b n _ _ _ hk hV IR.len hb IR.prot hcov)
      · intro H hH
        rcases List.mem_append.mp hH with hH | hH
        · simp [subs, hEL2 H hH]
        · simp [subs, hER2 H hH]
      · simp only [List.length_append, fsize]
        omega

/-- **Özgün ağaçta PIT'in doğruluğu.** -/
theorem pitOrig_correct [CharZero K] (n : ℕ) (F : Formula K) (hV : ∀ j ∈ F.leafVars, j < n) :
    pitOrig n F = true ↔ F.toPoly = 0 :=
  (prep3_spec (maxReads F) _ n (budget_neff _ n) F (List.replicate n 0) [] (readK_maxReads F) hV
    (by simp) (by simp)).zero

end Orig

end Formula

end NexusPit
