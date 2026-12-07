import NexusPit.Mach1

/-!
NEXUS-PIT — NX-094 (4): makine kapı adımı ve aşağıdan yukarı yürütme.

* `gateM`, `prepM`: `gate3`/`prep3` ile aynı hesap, açık listeler ve sadeleştirilmemiş
  kesirlerle, her temel işlem bedeliyle (`gateM_fst`, `prepM_fst`).
* `prep3_struct`: nokta uzunluğu `n`, koordinatlar `≤ (u + fsize G)·s²k`, korunanlara en çok
  `fsize G` alt formül eklenir.
* `gateM_cost_le`, `prepM_cost_le`: bedel `≤ fsize G · c · (H(11s+2) + 20(s+1)⁴ + s + 3)`,
  `H` vuruş noktası sayısı, `c` işlem başı sınır.
-/

namespace NexusPit

namespace Formula

section Struct

variable {K : Type*} [Field K] [DecidableEq K]

theorem gate3_cases (k b n : ℕ) (v : Formula K) (σ : List ℕ) (Ps : List (Formula K)) :
    gate3 k b n v σ Ps = none ∨ gate3 k b n v σ Ps = some σ ∨
    ∃ t h, t ≤ scanBound (Ps ++ [v]) ∧ h ∈ pts k n b ∧
      gate3 k b n v σ Ps = some (lineP σ h t) := by
  rcases hf : (pts k n b).find? (fun h => decide (evalL (addP h σ) v ≠ 0)) with _ | h
  · left
    simp only [gate3, hf]
  · rcases ht : (List.range (scanBound (Ps ++ [v]) + 1)).find?
        (fun t => (Ps ++ [v]).all (fun H => decide (evalL (lineP σ h t) H ≠ 0))) with _ | t
    · right
      left
      simp only [gate3, hf, ht]
    · right
      right
      refine ⟨t, h, ?_, List.mem_of_find?_eq_some hf, by simp only [gate3, hf, ht]⟩
      have := List.mem_of_find?_eq_some ht
      rw [List.mem_range] at this
      omega

omit [Field K] [DecidableEq K] in
theorem pt_le_of_mem_pts {k n b : ℕ} {h : List ℕ} (hh : h ∈ pts k n b) (j : ℕ) : pt h j ≤ k :=
  le_pt_bound (le_of_mem_pts k n b h hh) j

theorem gate3_pt (k b n s : ℕ) (v : Formula K) (σ : List ℕ) (Ps : List (Formula K))
    (hσl : σ.length = n) (hQ : ∀ H ∈ Ps ++ [v], fsize H ≤ s) (hlen : (Ps ++ [v]).length ≤ s)
    (D : ℕ) (hσ : ∀ j, pt σ j ≤ D) (σ' : List ℕ) (h' : gate3 k b n v σ Ps = some σ') :
    σ'.length = n ∧ ∀ j, pt σ' j ≤ D + s * s * k := by
  rcases gate3_cases k b n v σ Ps with h | h | ⟨t, h, ht, hh, he⟩
  · rw [h] at h'
    cases h'
  · rw [h] at h'
    cases h'
    exact ⟨hσl, fun j => le_trans (hσ j) (Nat.le_add_right _ _)⟩
  · rw [he] at h'
    cases h'
    have hhl : h.length = n := length_of_mem_pts k n b h hh
    refine ⟨by rw [length_lineP σ h t (by rw [hhl, hσl]), hσl], fun j => ?_⟩
    rw [pt_lineP σ h t (by rw [hhl, hσl])]
    have h1 := scanBound_le _ s hQ
    have h2 : t ≤ s * s := le_trans ht (le_trans h1 (Nat.mul_le_mul_right s hlen))
    exact Nat.add_le_add (hσ j) (Nat.mul_le_mul h2 (pt_le_of_mem_pts hh j))

/-- **Yapısal sınırlar** (doğruluktan bağımsız). -/
theorem prep3_struct (k b n s : ℕ) : ∀ (G : Formula K) (σ : List ℕ) (Ps : List (Formula K))
    (u : ℕ), σ.length = n → (∀ j, pt σ j ≤ u * (s * s * k)) → (∀ H ∈ Ps, fsize H ≤ s) →
    Ps.length ≤ u → u + fsize G ≤ s →
    (prep3 k b n G σ Ps).pt.length = n ∧
    (∀ j, pt (prep3 k b n G σ Ps).pt j ≤ (u + fsize G) * (s * s * k)) ∧
    ∃ E, (prep3 k b n G σ Ps).prot = Ps ++ E ∧ (∀ H ∈ E, H ∈ G.subs) ∧ E.length ≤ fsize G
  | const c, σ, Ps, u, hl, hσ, _, _, _ => by
      refine ⟨hl, fun j => le_trans (hσ j) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),
        [], by simp [prep3], by simp, by simp⟩
  | leaf i a b', σ, Ps, u, hl, hσ, hPs, hPl, hu => by
      have hf : fsize (leaf i a b' : Formula K) = 1 := rfl
      rw [hf] at hu ⊢
      have hQ : ∀ H ∈ Ps ++ [leaf i a b'], fsize H ≤ s := by
        intro H hH
        rcases List.mem_append.mp hH with h | h
        · exact hPs H h
        · rw [List.mem_singleton] at h
          subst h
          simp only [fsize]
          omega
      simp only [prep3]
      rcases hg : gate3 k b n (leaf i a b') σ Ps with _ | σ'
      · refine ⟨hl, fun j => le_trans (hσ j) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),
          [], by simp, by simp, by simp⟩
      · dsimp only
        obtain ⟨h1, h2⟩ := gate3_pt k b n s _ σ Ps hl hQ (by simp; omega) _ hσ σ' hg
        refine ⟨h1, fun j => ?_, [leaf i a b'], rfl, by simp [subs], by simp⟩
        have := h2 j
        have e : (u + 1) * (s * s * k) = u * (s * s * k) + s * s * k := by ring
        omega
  | add α β L R, σ, Ps, u, hl, hσ, hPs, hPl, hu => by
      have hfG : fsize (add α β L R) = fsize L + fsize R + 1 := rfl
      obtain ⟨l1, l2, EL, hEL1, hEL2, hEL3⟩ := prep3_struct k b n s L σ Ps u hl hσ hPs hPl
        (by omega)
      have hPs' : ∀ H ∈ (prep3 k b n L σ Ps).prot, fsize H ≤ s := by
        intro H hH
        rw [hEL1] at hH
        rcases List.mem_append.mp hH with h | h
        · exact hPs H h
        · have := fsize_le_of_mem_subs (hEL2 H h)
          omega
      obtain ⟨r1, r2, ER, hER1, hER2, hER3⟩ := prep3_struct k b n s R (prep3 k b n L σ Ps).pt
        (prep3 k b n L σ Ps).prot (u + fsize L) l1 l2 hPs'
        (by rw [hEL1, List.length_append]; omega) (by omega)
      simp only [prep3]
      generalize prep3 k b n L σ Ps = rL at hEL1 hEL2 hPs' r1 r2 hER1 ⊢
      generalize prep3 k b n R rL.pt rL.prot = rR at r1 r2 hER1 ⊢
      have hQ : ∀ H ∈ rR.prot ++ [add α β L R], fsize H ≤ s := by
        intro H hH
        rcases List.mem_append.mp hH with h | h
        · rw [hER1] at h
          rcases List.mem_append.mp h with h | h
          · exact hPs' H h
          · have := fsize_le_of_mem_subs (hER2 H h)
            omega
        · rw [List.mem_singleton] at h
          subst h
          omega
      have hlen : (rR.prot ++ [add α β L R]).length ≤ s := by
        rw [List.length_append, hER1, List.length_append, hEL1, List.length_append]
        simp
        omega
      rcases hg : gate3 k b n (add α β L R) rR.pt rR.prot with _ | σ'
      · refine ⟨r1, fun j => le_trans (r2 j) (Nat.mul_le_mul_right _ (by omega)),
          EL ++ ER, by simp [hER1, hEL1], ?_, by simp; omega⟩
        intro H hH
        rcases List.mem_append.mp hH with h | h
        · simp [subs, hEL2 H h]
        · simp [subs, hER2 H h]
      · dsimp only
        obtain ⟨h1, h2⟩ := gate3_pt k b n s _ rR.pt rR.prot r1 hQ hlen _ r2 σ' hg
        refine ⟨h1, fun j => ?_, EL ++ ER ++ [add α β L R], by simp [hER1, hEL1], ?_,
          by simp; omega⟩
        · have := h2 j
          have e : (u + (fsize L + fsize R + 1)) * (s * s * k) =
              (u + fsize L + fsize R) * (s * s * k) + s * s * k := by ring
          rw [hfG]
          omega
        · intro H hH
          rcases List.mem_append.mp hH with h | h
          · rcases List.mem_append.mp h with h | h
            · simp [subs, hEL2 H h]
            · simp [subs, hER2 H h]
          · rw [List.mem_singleton] at h
            subst h
            exact mem_subs_self _
  | mul α β L R, σ, Ps, u, hl, hσ, hPs, hPl, hu => by
      have hfG : fsize (mul α β L R) = fsize L + fsize R + 1 := rfl
      obtain ⟨l1, l2, EL, hEL1, hEL2, hEL3⟩ := prep3_struct k b n s L σ Ps u hl hσ hPs hPl
        (by omega)
      have hPs' : ∀ H ∈ (prep3 k b n L σ Ps).prot, fsize H ≤ s := by
        intro H hH
        rw [hEL1] at hH
        rcases List.mem_append.mp hH with h | h
        · exact hPs H h
        · have := fsize_le_of_mem_subs (hEL2 H h)
          omega
      obtain ⟨r1, r2, ER, hER1, hER2, hER3⟩ := prep3_struct k b n s R (prep3 k b n L σ Ps).pt
        (prep3 k b n L σ Ps).prot (u + fsize L) l1 l2 hPs'
        (by rw [hEL1, List.length_append]; omega) (by omega)
      simp only [prep3]
      generalize prep3 k b n L σ Ps = rL at hEL1 hEL2 hPs' r1 r2 hER1 ⊢
      generalize prep3 k b n R rL.pt rL.prot = rR at r1 r2 hER1 ⊢
      have hQ : ∀ H ∈ rR.prot ++ [mul α β L R], fsize H ≤ s := by
        intro H hH
        rcases List.mem_append.mp hH with h | h
        · rw [hER1] at h
          rcases List.mem_append.mp h with h | h
          · exact hPs' H h
          · have := fsize_le_of_mem_subs (hER2 H h)
            omega
        · rw [List.mem_singleton] at h
          subst h
          omega
      have hlen : (rR.prot ++ [mul α β L R]).length ≤ s := by
        rw [List.length_append, hER1, List.length_append, hEL1, List.length_append]
        simp
        omega
      rcases hg : gate3 k b n (mul α β L R) rR.pt rR.prot with _ | σ'
      · refine ⟨r1, fun j => le_trans (r2 j) (Nat.mul_le_mul_right _ (by omega)),
          EL ++ ER, by simp [hER1, hEL1], ?_, by simp; omega⟩
        intro H hH
        rcases List.mem_append.mp hH with h | h
        · simp [subs, hEL2 H h]
        · simp [subs, hER2 H h]
      · dsimp only
        obtain ⟨h1, h2⟩ := gate3_pt k b n s _ rR.pt rR.prot r1 hQ hlen _ r2 σ' hg
        refine ⟨h1, fun j => ?_, EL ++ ER ++ [mul α β L R], by simp [hER1, hEL1], ?_,
          by simp; omega⟩
        · have := h2 j
          have e : (u + (fsize L + fsize R + 1)) * (s * s * k) =
              (u + fsize L + fsize R) * (s * s * k) + s * s * k := by ring
          rw [hfG]
          omega
        · intro H hH
          rcases List.mem_append.mp hH with h | h
          · rcases List.mem_append.mp h with h | h
            · simp [subs, hEL2 H h]
            · simp [subs, hER2 H h]
          · rw [List.mem_singleton] at h
            subst h
            exact mem_subs_self _

end Struct

section Machine

/-- Vuruş noktası sınaması: `h + σ` kur ve `v`'yi değerlendir. -/
def hitTestM (mc : MCost) (v : Formula ℚ) (σ h : List ℕ) : Bool × ℕ :=
  ((testM mc (addPM mc h σ).fst v).fst,
    mc.step + (addPM mc h σ).snd + (testM mc (addPM mc h σ).fst v).snd)

/-- Doğru taraması: `σ + t·h` kur ve korunanların hepsini sına (kısa devreli). -/
def lineTestM (mc : MCost) (Qs : List (Formula ℚ)) (σ h : List ℕ) (t : ℕ) : Bool × ℕ :=
  ((allC (testM mc (linePM mc t σ h).fst) Qs).fst,
    mc.step + (linePM mc t σ h).snd + (allC (testM mc (linePM mc t σ h).fst) Qs).snd)

/-- Tarama sınırı: her formülün yapraklarını dolaşıp say, topla. -/
def scanBoundM (mc : MCost) : List (Formula ℚ) → ℕ × ℕ
  | [] => (0, mc.step)
  | H :: Hs => (nLeaves H + (scanBoundM mc Hs).fst,
      fsize H * mc.step + mc.nadd (nLeaves H) (scanBoundM mc Hs).fst + (scanBoundM mc Hs).snd)

/-- `[0, B]` listesini kurma. -/
def rangeM (mc : MCost) (B : ℕ) : List ℕ × ℕ :=
  (List.range (B + 1), ((List.range (B + 1)).map mc.cons).sum + mc.step)

/-- **Makine kapı adımı.** `gate3` ile aynı hesap, bedeliyle. -/
def gateM (mc : MCost) (P : List (List ℕ)) (v : Formula ℚ) (σ : List ℕ)
    (Ps : List (Formula ℚ)) : Option (List ℕ) × ℕ :=
  match findC (hitTestM mc v σ) P with
  | (none, c1) => (none, c1)
  | (some h, c1) =>
      match findC (lineTestM mc (Ps ++ [v]) σ h)
          (rangeM mc (scanBoundM mc (Ps ++ [v])).fst).fst with
      | (none, c2) => (some σ, c1 + (Ps.length + 1) * mc.step + (scanBoundM mc (Ps ++ [v])).snd +
          (rangeM mc (scanBoundM mc (Ps ++ [v])).fst).snd + c2)
      | (some t, c2) => (some (linePM mc t σ h).fst, c1 + (Ps.length + 1) * mc.step +
          (scanBoundM mc (Ps ++ [v])).snd + (rangeM mc (scanBoundM mc (Ps ++ [v])).fst).snd + c2 +
          (linePM mc t σ h).snd)

/-- **Makine yürütmesi** (aşağıdan yukarı, özgün ağaç). -/
def prepM (mc : MCost) (P : List (List ℕ)) :
    Formula ℚ → List ℕ → List (Formula ℚ) → St ℚ × ℕ
  | const c, σ, Ps =>
      (⟨σ, Ps, decide ((qrat c).num = 0)⟩, mc.step + mc.ofRat c + mc.zero (qrat c))
  | leaf i a b', σ, Ps =>
      match gateM mc P (leaf i a b') σ Ps with
      | (none, cg) => (⟨σ, Ps, true⟩, mc.step + cg)
      | (some σ', cg) =>
          (⟨σ', Ps ++ [leaf i a b'], false⟩, mc.step + cg + (Ps.length + 1) * mc.step)
  | add α β L R, σ, Ps =>
      match gateM mc P (add α β L R) (prepM mc P R (prepM mc P L σ Ps).fst.pt
          (prepM mc P L σ Ps).fst.prot).fst.pt
          (prepM mc P R (prepM mc P L σ Ps).fst.pt (prepM mc P L σ Ps).fst.prot).fst.prot with
      | (none, cg) =>
          (⟨(prepM mc P R (prepM mc P L σ Ps).fst.pt (prepM mc P L σ Ps).fst.prot).fst.pt,
            (prepM mc P R (prepM mc P L σ Ps).fst.pt (prepM mc P L σ Ps).fst.prot).fst.prot, true⟩,
            mc.step + (prepM mc P L σ Ps).snd +
              (prepM mc P R (prepM mc P L σ Ps).fst.pt (prepM mc P L σ Ps).fst.prot).snd + cg)
      | (some σ', cg) =>
          (⟨σ', (prepM mc P R (prepM mc P L σ Ps).fst.pt (prepM mc P L σ Ps).fst.prot).fst.prot ++
            [add α β L R], false⟩,
            mc.step + (prepM mc P L σ Ps).snd +
              (prepM mc P R (prepM mc P L σ Ps).fst.pt (prepM mc P L σ Ps).fst.prot).snd + cg +
              ((prepM mc P R (prepM mc P L σ Ps).fst.pt
                (prepM mc P L σ Ps).fst.prot).fst.prot.length + 1) * mc.step)
  | mul α β L R, σ, Ps =>
      match gateM mc P (mul α β L R) (prepM mc P R (prepM mc P L σ Ps).fst.pt
          (prepM mc P L σ Ps).fst.prot).fst.pt
          (prepM mc P R (prepM mc P L σ Ps).fst.pt (prepM mc P L σ Ps).fst.prot).fst.prot with
      | (none, cg) =>
          (⟨(prepM mc P R (prepM mc P L σ Ps).fst.pt (prepM mc P L σ Ps).fst.prot).fst.pt,
            (prepM mc P R (prepM mc P L σ Ps).fst.pt (prepM mc P L σ Ps).fst.prot).fst.prot, true⟩,
            mc.step + (prepM mc P L σ Ps).snd +
              (prepM mc P R (prepM mc P L σ Ps).fst.pt (prepM mc P L σ Ps).fst.prot).snd + cg)
      | (some σ', cg) =>
          (⟨σ', (prepM mc P R (prepM mc P L σ Ps).fst.pt (prepM mc P L σ Ps).fst.prot).fst.prot ++
            [mul α β L R], false⟩,
            mc.step + (prepM mc P L σ Ps).snd +
              (prepM mc P R (prepM mc P L σ Ps).fst.pt (prepM mc P L σ Ps).fst.prot).snd + cg +
              ((prepM mc P R (prepM mc P L σ Ps).fst.pt
                (prepM mc P L σ Ps).fst.prot).fst.prot.length + 1) * mc.step)

theorem scanBoundM_fst (mc : MCost) : ∀ Hs : List (Formula ℚ),
    (scanBoundM mc Hs).fst = scanBound Hs
  | [] => rfl
  | H :: Hs => by simp [scanBoundM, scanBound, scanBoundM_fst mc Hs]

theorem gateM_fst (mc : MCost) (k b n : ℕ) (v : Formula ℚ) (σ : List ℕ)
    (Ps : List (Formula ℚ)) : (gateM mc (pts k n b) v σ Ps).fst = gate3 k b n v σ Ps := by
  have e1 : (findC (hitTestM mc v σ) (pts k n b)).fst =
      (pts k n b).find? (fun h => decide (evalL (addP h σ) v ≠ 0)) := by
    rw [findC_fst]
    simp only [hitTestM, testM_fst, addPM_fst]
  rcases hf : findC (hitTestM mc v σ) (pts k n b) with ⟨_ | h, c1⟩
  · rw [hf] at e1
    simp only at e1
    simp only [gateM, hf, gate3, ← e1]
  · rw [hf] at e1
    simp only at e1
    have e2 : (findC (lineTestM mc (Ps ++ [v]) σ h)
        (rangeM mc (scanBoundM mc (Ps ++ [v])).fst).fst).fst =
        (List.range (scanBound (Ps ++ [v]) + 1)).find?
          (fun t => (Ps ++ [v]).all (fun H => decide (evalL (lineP σ h t) H ≠ 0))) := by
      rw [findC_fst]
      simp only [lineTestM, allC_fst, testM_fst, linePM_fst, rangeM, scanBoundM_fst]
    rcases hg : findC (lineTestM mc (Ps ++ [v]) σ h)
        (rangeM mc (scanBoundM mc (Ps ++ [v])).fst).fst with ⟨_ | t, c2⟩
    · rw [hg] at e2
      simp only at e2
      simp only [gateM, hf, hg, gate3, ← e1, ← e2]
    · rw [hg] at e2
      simp only at e2
      simp only [gateM, hf, hg, gate3, ← e1, ← e2, linePM_fst]

theorem prepM_fst (mc : MCost) (k b n : ℕ) : ∀ (G : Formula ℚ) (σ : List ℕ)
    (Ps : List (Formula ℚ)), (prepM mc (pts k n b) G σ Ps).fst = prep3 k b n G σ Ps
  | const c, σ, Ps => by
      simp only [prepM, prep3, Rat.num_eq_zero, qrat]
  | leaf i a b', σ, Ps => by
      have e := gateM_fst mc k b n (leaf i a b') σ Ps
      rcases hg : gateM mc (pts k n b) (leaf i a b') σ Ps with ⟨_ | σ', cg⟩
      · rw [hg] at e
        simp only at e
        simp only [prepM, prep3, hg, ← e]
      · rw [hg] at e
        simp only at e
        simp only [prepM, prep3, hg, ← e]
  | add α β L R, σ, Ps => by
      have IL := prepM_fst mc k b n L σ Ps
      have IR := prepM_fst mc k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot
      simp only [prepM, prep3]
      rw [IL, IR]
      have e := gateM_fst mc k b n (add α β L R)
        (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).pt
        (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).prot
      rcases hg : gateM mc (pts k n b) (add α β L R)
          (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).pt
          (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).prot
        with ⟨_ | σ', cg⟩
      · rw [hg] at e
        simp only at e
        simp only [← e]
      · rw [hg] at e
        simp only at e
        simp only [← e]
  | mul α β L R, σ, Ps => by
      have IL := prepM_fst mc k b n L σ Ps
      have IR := prepM_fst mc k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot
      simp only [prepM, prep3]
      rw [IL, IR]
      have e := gateM_fst mc k b n (mul α β L R)
        (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).pt
        (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).prot
      rcases hg : gateM mc (pts k n b) (mul α β L R)
          (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).pt
          (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).prot
        with ⟨_ | σ', cg⟩
      · rw [hg] at e
        simp only at e
        simp only [← e]
      · rw [hg] at e
        simp only at e
        simp only [← e]

end Machine

end Formula

end NexusPit
