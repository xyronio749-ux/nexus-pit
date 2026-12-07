import NexusPit.Construct3

/-!
NEXUS-PIT — NX-092 kurulum (4): yerel koşulların kanıtı ve yapıdan rank sınırı.

Kısıtlama: `H` dışındaki değişkenler `𝔽(y)` sabitleri (`restrictSym`). Omurga birleşimi
`U = OnSpine k P`, yuva `slotC`, etiket `labC`, yön `bwdC`.

* `linkOK_construct`, `disjoint_construct`, `labMono_construct`: zincir bağı, dallanmada
  ayrıklık, etiket monotonluğu.
* `local_construct`: `Good`, `LabGood`, `SideVars` her omurga düğümünde.
* `hardness_of_structure`: `Setup` + biçim + NX hipotezi + `p ≠ 0` + `∏_{x ∈ H} x ∣ p` ⇒
  `|H| + 1 ≤ 2^(2^k (k+1)) · 2^(2^k (k+1))`.
-/

namespace NexusPit

namespace Formula

open MvPolynomial

/-- Simgesel kısıtlamanın katsayı gömmesi. -/
noncomputable abbrev phiS (K : Type*) [Field K] : K →+* SymField K := (symEmbed (K := K)).comp C

/-- Simgesel kısıtlamanın sabitleri: `x_j ↦ y_j`. -/
noncomputable abbrev cS (K : Type*) [Field K] : ℕ → SymField K := fun j => symEmbed (K := K) (X j)

section Local

variable {K : Type*} [Field K] {F : Formula K} {k : ℕ} {P : ℕ → List Bool} {H I : Finset ℕ}
  {i0 i1 : ℕ} {cnt : (Fin k → Bool) → ℕ}


omit [Field K] in
/-- Konum bir kapıysa `subAt` onu verir; kapı tektir. -/
theorem gate_of_chain {c : List Bool} {G : Formula K} (hc : IsChain F k P c)
    (hG : F.subAt c = some G) : G.isGate = true := by
  obtain ⟨_, ⟨G', hG', hgate⟩, _⟩ := hc
  rw [hG] at hG'
  cases hG'
  exact hgate

theorem activeSlot_chain {c : List Bool} {G : Formula K} (hc : IsChain F k P c)
    (hG : F.subAt c = some G) :
    activeSlot (OnSpine k P) (slotC F k P H) (G.restrict (· ∈ H) (phiS K) (cS K)) c =
      slotC F k P H c := by
  have hgate := gate_of_chain hc hG
  obtain ⟨_, _, hx⟩ := hc
  cases G with
  | add α β L R =>
    by_cases h1 : OnSpine k P (c ++ [false])
    · have h2 : ¬ OnSpine k P (c ++ [true]) := hx.mp h1
      simp [restrict, activeSlot, h1, h2]
    · have h2 : OnSpine k P (c ++ [true]) := by
        by_contra h2
        exact h1 (hx.mpr h2)
      simp [restrict, activeSlot, h1, h2]
  | mul α β L R =>
    by_cases h1 : OnSpine k P (c ++ [false])
    · have h2 : ¬ OnSpine k P (c ++ [true]) := hx.mp h1
      simp [restrict, activeSlot, h1, h2]
    · have h2 : OnSpine k P (c ++ [true]) := by
        by_contra h2
        exact h1 (hx.mpr h2)
      simp [restrict, activeSlot, h1, h2]
  | leaf _ _ _ => simp [isGate] at hgate
  | const _ => simp [isGate] at hgate

omit [Field K] in
theorem slotC_some {c : List Bool} {τ : (Fin k → Bool) × Fin (k + 1)}
    (h : slotC F k P H c = some τ) :
    IsChain F k P c ∧ HasNear F k P H c ∧ τ.1 = part k P c ∧
      τ.2.val = min (blockOf F k P H c) k := by
  classical
  unfold slotC at h
  split_ifs at h with hc
  · cases h
    exact ⟨hc.1, hc.2, rfl, rfl⟩

omit [Field K] in
theorem slotC_of {c : List Bool} (hc : IsChain F k P c) (hn : HasNear F k P H c) :
    slotC F k P H c = some (part k P c,
      ⟨min (blockOf F k P H c) k, Nat.lt_succ_of_le (min_le_right _ _)⟩) := by
  classical
  unfold slotC
  simp only [hc, hn, and_self, ↓reduceIte]

omit [Field K] in
theorem part_eq_of_sandwich {c c' d : List Bool} (h1 : c <+: c') (h2 : c' <+: d)
    (hpd : part k P d = part k P c) : part k P c' = part k P c := by
  funext t
  have a1 := part_le_of_prefix (k := k) (P := P) h1 t
  have a2 := part_le_of_prefix (k := k) (P := P) h2 t
  have a3 := congrFun hpd t
  cases hc : part k P c t <;> cases hc' : part k P c' t <;> simp_all

omit [Field K] in
/-- Alt düğüm ayrık iki çocuktan farklı yönlere iniyorsa önekleri karşılaştırılamaz. -/
theorem not_comparable_branch {c d d' : List Bool} (hd : c ++ [false] <+: d)
    (hd' : c ++ [true] <+: d') : ¬ (d <+: d' ∨ d' <+: d) := by
  rintro (h | h)
  · have := List.prefix_or_prefix_of_prefix (hd.trans h) hd'
    rcases this with h' | h' <;> simpa using (List.prefix_append_right_inj c).mp h'
  · have := List.prefix_or_prefix_of_prefix hd (hd'.trans h)
    rcases this with h' | h' <;> simpa using (List.prefix_append_right_inj c).mp h'

omit [Field K] in
/-- Yuvası olan düğümün altında aynı yuvalı her düğüm aynı parçada ve en az aynı bloktadır. -/
theorem below_same_slot (hS : Setup F k P H I i0 i1 cnt) {c d : List Bool}
    {τ : (Fin k → Bool) × Fin (k + 1)} (_hcd : c <+: d) (hτc : slotC F k P H c = some τ)
    (hτd : slotC F k P H d = some τ) :
    part k P d = part k P c ∧ blockOf F k P H d = blockOf F k P H c := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := slotC_some hτc
  obtain ⟨hd1, hd2, hd3, hd4⟩ := slotC_some hτd
  have hpart : part k P d = part k P c := hd3.symm.trans hc3
  refine ⟨hpart, ?_⟩
  have b1 := blockOf_lt hS hc2
  have b2 := blockOf_lt hS hd2
  have : min (blockOf F k P H d) k = min (blockOf F k P H c) k := hd4.symm.trans hc4
  rw [min_eq_left b1.le, min_eq_left b2.le] at this
  exact this

/-- **Zincir bağı.** -/
theorem linkOK_construct (hS : Setup F k P H I i0 i1 cnt) {c : List Bool} {L : Formula K}
    (hc : IsChain F k P c) (hL : F.subAt (c ++ [dirOf k P c]) = some L) :
    LinkOK (OnSpine k P) (slotC F k P H) c (L.restrict (· ∈ H) (phiS K) (cS K))
      (c ++ [dirOf k P c]) := by
  intro τ hτ
  obtain ⟨_, hn, hτ1, hτ2⟩ := slotC_some hτ
  set c' := c ++ [dirOf k P c] with hc'
  have hcc' : c <+: c' := List.prefix_append _ _
  by_cases hA : IsChain F k P c' ∧ part k P c' = part k P c ∧
      blockOf F k P H c' = blockOf F k P H c
  · left
    obtain ⟨hA1, hA2, hA3⟩ := hA
    have hn' := (mono_near hS hcc' hA2.symm hn).1
    rw [activeSlot_chain hA1 hL, slotC_of hA1 hn', ← hτ, slotC_of hc hn]
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq]
    exact ⟨hA2, by rw [hA3]⟩
  · right
    intro hmem
    obtain ⟨e, ⟨G', hG'⟩, hse⟩ := mem_used_imp (OnSpine k P) (slotC F k P H) _ c' τ hmem
    set d := c' ++ e with hd
    have hc'd : c' <+: d := List.prefix_append _ _
    obtain ⟨hpd, hbd⟩ := below_same_slot hS (hcc'.trans hc'd) hτ hse
    have hpc' := part_eq_of_sandwich hcc' hc'd hpd
    obtain ⟨hn', hb1, _⟩ := mono_near hS hcc' hpc'.symm hn
    obtain ⟨_, hb2, _⟩ := mono_near hS hc'd (by rw [hpd, hpc']) hn'
    have hbc' : blockOf F k P H c' = blockOf F k P H c := by omega
    have hnc : ¬ IsChain F k P c' := fun h => hA ⟨h, hpc', hbc'⟩
    obtain ⟨hd1, _, _, _⟩ := slotC_some hse
    rcases e with _ | ⟨b, e'⟩
    · simp only [List.append_nil] at hd
      exact hnc (hd ▸ hd1)
    · -- `c'` kapıdır; iki çocuğu da omurgadaysa parça değişir, hiçbiri değilse `d` omurgada olamaz
      have hUd : OnSpine k P d := hd1.1
      have hUb : OnSpine k P (c' ++ [b]) := onSpine_of_prefix hUd ⟨e', by simp [hd]⟩
      have hLg : L.isGate = true := by
        cases L with
        | add _ _ _ _ => rfl
        | mul _ _ _ _ => rfl
        | leaf i a b' =>
          unfold restrict at hG'
          split_ifs at hG' <;> simp [subAt] at hG'
        | const _ => simp [restrict, subAt] at hG'
      have hUc' : OnSpine k P c' := onSpine_of_prefix hUd hc'd
      have hboth : OnSpine k P (c' ++ [false]) ∧ OnSpine k P (c' ++ [true]) := by
        by_contra hnb
        apply hnc
        refine ⟨hUc', ⟨L, hL, hLg⟩, ?_⟩
        constructor
        · intro hf ht
          exact hnb ⟨hf, ht⟩
        · intro ht
          cases b
          · exact hUb
          · exact absurd ht (by simpa using hUb)
      obtain ⟨t, ht, hpt⟩ : OnSpine k P (c' ++ [!b]) := by
        cases b
        · exact hboth.2
        · exact hboth.1
      have h1 : part k P c' ⟨t, ht⟩ = true := by
        simp only [part, decide_eq_true_eq]
        exact (List.prefix_append _ _).trans hpt
      have h2 : part k P d ⟨t, ht⟩ = false := by
        simp only [part, decide_eq_false_iff_not]
        intro hdt
        have hbd' : c' ++ [b] <+: P t := (show c' ++ [b] <+: d from ⟨e', by simp [hd]⟩).trans hdt
        rcases List.prefix_or_prefix_of_prefix hbd' hpt with h | h <;>
          · have := (List.prefix_append_right_inj c').mp h
            cases b <;> simp at this
      rw [hpd, ← hpc'] at h2
      rw [h1] at h2
      simp at h2

/-- **Dallanmada yuvalar ayrık.** -/
theorem disjoint_construct {c : List Bool} {L R : Formula K} :
    Disjoint
      (used (OnSpine k P) (slotC F k P H) (L.restrict (· ∈ H) (phiS K) (cS K)) (c ++ [false]))
      (used (OnSpine k P) (slotC F k P H) (R.restrict (· ∈ H) (phiS K) (cS K)) (c ++ [true])) := by
  rw [Finset.disjoint_left]
  intro τ hL hR
  obtain ⟨e, _, hse⟩ := mem_used_imp (OnSpine k P) (slotC F k P H) _ _ τ hL
  obtain ⟨e', _, hse'⟩ := mem_used_imp (OnSpine k P) (slotC F k P H) _ _ τ hR
  obtain ⟨hd1, _, hd3, _⟩ := slotC_some hse
  obtain ⟨_, _, hd3', _⟩ := slotC_some hse'
  have hcomp := part_comparable hd1.1 (hd3.symm.trans hd3')
  exact not_comparable_branch (List.prefix_append _ _) (List.prefix_append _ _) hcomp

/-- **Etiket monotonluğu.** -/
theorem labMono_construct (hS : Setup F k P H I i0 i1 cnt) {c : List Bool} {L : Formula K}
    (_hc : IsChain F k P c) :
    ∀ τ, slotC F k P H c = some τ →
      ∀ y ∈ labs (OnSpine k P) (slotC F k P H) (labC F k P H)
          (L.restrict (· ∈ H) (phiS K) (cS K)) (c ++ [dirOf k P c]) τ,
        y = labC F k P H c ∨
          (fun τ a b => if bwdC F k P i0 i1 τ then b < a else a < b) τ (labC F k P H c) y := by
  intro τ hτ y hy
  obtain ⟨e, _, hse, hle⟩ :=
    mem_labs_imp (OnSpine k P) (slotC F k P H) (labC F k P H) _ _ τ y hy
  have hcd : c <+: c ++ [dirOf k P c] ++ e :=
    (List.prefix_append _ _).trans (List.prefix_append _ _)
  obtain ⟨hpd, hbd⟩ := below_same_slot hS hcd hτ hse
  obtain ⟨_, hn, hτ1, hτ2⟩ := slotC_some hτ
  obtain ⟨_, _, hmono⟩ := mono_near hS hcd hpd.symm hn
  rcases hmono hbd.symm with h | h
  · left
    rw [← hle, ← h]
  · right
    have hb : bwdC F k P i0 i1 τ =
        ReadProfile.bwdOf (fun x a => pos F k P (part k P c) x a) i0 i1 (blockOf F k P H c) := by
      unfold bwdC
      rw [hτ1, hτ2, min_eq_left (blockOf_lt hS hn).le]
    simp only [hb]
    rw [← hle]
    exact h

omit [Field K] in
theorem child_subAt_add {c : List Bool} {α β : K} {L R : Formula K}
    (hG : F.subAt c = some (add α β L R)) :
    F.subAt (c ++ [false]) = some L ∧ F.subAt (c ++ [true]) = some R := by
  rw [subAt_child false hG, subAt_child true hG]
  simp [subAt, subAt_nil]

omit [Field K] in
theorem child_subAt_mul {c : List Bool} {α β : K} {L R : Formula K}
    (hG : F.subAt c = some (mul α β L R)) :
    F.subAt (c ++ [false]) = some L ∧ F.subAt (c ++ [true]) = some R := by
  rw [subAt_child false hG, subAt_child true hG]
  simp [subAt, subAt_nil]

omit [Field K] in
/-- Yan alt ağaçtaki `H` yaprağı okuma verir. -/
theorem read_of_side {c : List Bool} {S : Formula K} (hch : IsChain F k P c)
    (hS : F.subAt (sideOf k P c) = some S) {q : List Bool} {x : ℕ} (hq : (q, x) ∈ S.leafList) :
    ReadAt F k P x c :=
  ⟨hch, sideOf k P c ++ q, (mem_leafList_subAt (sideOf k P c) F S hS q x).mp hq,
    List.prefix_append _ _⟩

/-- Zincir düğümünün yan koşulları (sabitlik ve tek değişken). -/
theorem side_conditions (hS : Setup F k P H I i0 i1 cnt) {c : List Bool} {S : Formula K}
    (hch : IsChain F k P c) (hSa : F.subAt (sideOf k P c) = some S) :
    (slotC F k P H c = none → ∃ a, (S.restrict (· ∈ H) (phiS K) (cS K)).toPoly = C a) ∧
    (∀ τ, slotC F k P H c = some τ →
      (S.restrict (· ∈ H) (phiS K) (cS K)).toPoly ∈ supported (SymField K)
        ({labC F k P H c} : Set ℕ)) := by
  constructor
  · intro hnone
    apply restrict_const_of_no_sel
    intro q x hq hx
    have hread := read_of_side hch hSa hq
    have hn := (nearRead_self (H := H) ⟨x, hx, hread⟩).1
    rw [slotC_of hch hn] at hnone
    cases hnone
  · intro τ _
    apply restrict_supported
    intro q x hq hx
    have hread := read_of_side hch hSa hq
    obtain ⟨_, hself⟩ := nearRead_self (H := H) ⟨x, hx, hread⟩
    unfold labC
    rw [hself, readVar_eq hS.hside hS.hHI hx hread]

/-- **Yerel koşullar her omurga düğümünde.** -/
theorem local_construct (hS : Setup F k P H I i0 i1 cnt) :
    ∀ (G : Formula K) (c : List Bool), F.subAt c = some G → OnSpine k P c →
      Good (OnSpine k P) (slotC F k P H) (G.restrict (· ∈ H) (phiS K) (cS K)) c ∧
      LabGood (OnSpine k P) (slotC F k P H) (labC F k P H)
        (fun τ a b => if bwdC F k P i0 i1 τ then b < a else a < b)
        (G.restrict (· ∈ H) (phiS K) (cS K)) c ∧
      SideVars (OnSpine k P) (slotC F k P H) (labC F k P H)
        (G.restrict (· ∈ H) (phiS K) (cS K)) c
  | add α β L R, c, hG, hU => by
      obtain ⟨hL, hR⟩ := child_subAt_add hG
      by_cases h1 : OnSpine k P (c ++ [false]) <;> by_cases h2 : OnSpine k P (c ++ [true])
      · obtain ⟨gL, lL, sL⟩ := local_construct hS L _ hL h1
        obtain ⟨gR, lR, sR⟩ := local_construct hS R _ hR h2
        simp only [restrict, Good, LabGood, SideVars, h1, h2, ↓reduceIte]
        exact ⟨⟨gL, gR, disjoint_construct⟩, ⟨lL, lR⟩, ⟨sL, sR⟩⟩
      · obtain ⟨gL, lL, sL⟩ := local_construct hS L _ hL h1
        have hch : IsChain F k P c := ⟨hU, ⟨_, hG, rfl⟩, by simp [h1, h2]⟩
        have hdir : dirOf k P c = false := by simp [dirOf, h2]
        have hside : sideOf k P c = c ++ [true] := by simp [sideOf, hdir]
        obtain ⟨sc1, sc2⟩ := side_conditions hS hch (S := R) (by rw [hside]; exact hR)
        have hlink := linkOK_construct hS hch (L := L) (by rw [hdir]; exact hL)
        have hmono := labMono_construct (L := L) hS hch
        rw [hdir] at hlink hmono
        simp only [restrict, Good, LabGood, SideVars, h1, h2, ↓reduceIte]
        exact ⟨⟨gL, sc1, hlink⟩, ⟨lL, hmono⟩, ⟨sL, sc2⟩⟩
      · obtain ⟨gR, lR, sR⟩ := local_construct hS R _ hR h2
        have hch : IsChain F k P c := ⟨hU, ⟨_, hG, rfl⟩, by simp [h1, h2]⟩
        have hdir : dirOf k P c = true := by simp [dirOf, h2]
        have hside : sideOf k P c = c ++ [false] := by simp [sideOf, hdir]
        obtain ⟨sc1, sc2⟩ := side_conditions hS hch (S := L) (by rw [hside]; exact hL)
        have hlink := linkOK_construct hS hch (L := R) (by rw [hdir]; exact hR)
        have hmono := labMono_construct (L := R) hS hch
        rw [hdir] at hlink hmono
        simp only [restrict, Good, LabGood, SideVars, h1, h2, ↓reduceIte]
        exact ⟨⟨gR, sc1, hlink⟩, ⟨lR, hmono⟩, ⟨sR, sc2⟩⟩
      · have hc := restrict_const_of_no_sel (· ∈ H) (phiS K) (cS K) (add α β L R)
          (fun q x hq => hS.hend c hU _ hG (Or.inr ⟨h1, h2⟩) q x hq)
        simp only [Good, LabGood, SideVars, restrict, h1, h2, ↓reduceIte] at hc ⊢
        exact ⟨hc, trivial, trivial⟩
  | mul α β L R, c, hG, hU => by
      obtain ⟨hL, hR⟩ := child_subAt_mul hG
      by_cases h1 : OnSpine k P (c ++ [false]) <;> by_cases h2 : OnSpine k P (c ++ [true])
      · obtain ⟨gL, lL, sL⟩ := local_construct hS L _ hL h1
        obtain ⟨gR, lR, sR⟩ := local_construct hS R _ hR h2
        simp only [restrict, Good, LabGood, SideVars, h1, h2, ↓reduceIte]
        exact ⟨⟨gL, gR, disjoint_construct⟩, ⟨lL, lR⟩, ⟨sL, sR⟩⟩
      · obtain ⟨gL, lL, sL⟩ := local_construct hS L _ hL h1
        have hch : IsChain F k P c := ⟨hU, ⟨_, hG, rfl⟩, by simp [h1, h2]⟩
        have hdir : dirOf k P c = false := by simp [dirOf, h2]
        have hside : sideOf k P c = c ++ [true] := by simp [sideOf, hdir]
        obtain ⟨sc1, sc2⟩ := side_conditions hS hch (S := R) (by rw [hside]; exact hR)
        have hlink := linkOK_construct hS hch (L := L) (by rw [hdir]; exact hL)
        have hmono := labMono_construct (L := L) hS hch
        rw [hdir] at hlink hmono
        simp only [restrict, Good, LabGood, SideVars, h1, h2, ↓reduceIte]
        exact ⟨⟨gL, sc1, hlink⟩, ⟨lL, hmono⟩, ⟨sL, sc2⟩⟩
      · obtain ⟨gR, lR, sR⟩ := local_construct hS R _ hR h2
        have hch : IsChain F k P c := ⟨hU, ⟨_, hG, rfl⟩, by simp [h1, h2]⟩
        have hdir : dirOf k P c = true := by simp [dirOf, h2]
        have hside : sideOf k P c = c ++ [false] := by simp [sideOf, hdir]
        obtain ⟨sc1, sc2⟩ := side_conditions hS hch (S := L) (by rw [hside]; exact hL)
        have hlink := linkOK_construct hS hch (L := R) (by rw [hdir]; exact hR)
        have hmono := labMono_construct (L := R) hS hch
        rw [hdir] at hlink hmono
        simp only [restrict, Good, LabGood, SideVars, h1, h2, ↓reduceIte]
        exact ⟨⟨gR, sc1, hlink⟩, ⟨lR, hmono⟩, ⟨sR, sc2⟩⟩
      · have hc := restrict_const_of_no_sel (· ∈ H) (phiS K) (cS K) (mul α β L R)
          (fun q x hq => hS.hend c hU _ hG (Or.inr ⟨h1, h2⟩) q x hq)
        simp only [Good, LabGood, SideVars, restrict, h1, h2, ↓reduceIte] at hc ⊢
        exact ⟨hc, trivial, trivial⟩
  | leaf i a b, c, hG, hU => by
      have hi : i ∉ H := hS.hend c hU _ hG (Or.inl rfl) [] i (by simp [leafList])
      simp only [restrict, hi, ↓reduceIte, Good, LabGood, SideVars]
      exact ⟨trivial, trivial, trivial⟩
  | const d, c, _, _ => by
      simp only [restrict, Good, LabGood, SideVars]
      exact ⟨trivial, trivial, trivial⟩

/-- **Yapıdan rank sınırı.** -/
theorem hardness_of_structure (hS : Setup F k P H I i0 i1 cnt) (hW : F.WellFormed)
    (hNZ : F.NonzeroAtZero) (hne : F.toPoly ≠ 0) (hdiv : (∏ x ∈ H, X x) ∣ F.toPoly) :
    H.card + 1 ≤ 2 ^ (2 ^ k * (k + 1)) * 2 ^ (2 ^ k * (k + 1)) := by
  classical
  have hroot : OnSpine k P [] := ⟨0, hS.hk, List.nil_prefix⟩
  obtain ⟨hG, hL, hSV⟩ := local_construct hS F [] (subAt_nil F) hroot
  have hNZ' : (F.restrict (· ∈ H) (phiS K) (cS K)).NonzeroAtZero :=
    hNZ.restrictSym (· ∈ H)
  have hGU := gateUnits_of _ hNZ' (WellFormed.restrict (· ∈ H) (phiS K) (cS K) F hW)
  set xs := H.sort (· ≤ ·) with hxs
  have hsort : xs.Pairwise (· < ·) := (Finset.sortedLT_sort H).pairwise
  have hlabs : ∀ τ, labs (OnSpine k P) (slotC F k P H) (labC F k P H)
      (F.restrict (· ∈ H) (phiS K) (cS K)) [] τ ⊆ xs.toFinset := by
    intro τ y hy
    obtain ⟨e, _, hse, hle⟩ := mem_labs_imp (OnSpine k P) (slotC F k P H) (labC F k P H)
      _ [] τ y hy
    obtain ⟨_, hn, _, _⟩ := slotC_some hse
    have := (readVar_spec (nearRead_read hn).1).1
    rw [List.mem_toFinset, Finset.mem_sort, ← hle]
    exact this
  have hdiv' : (∏ x ∈ xs.toFinset, X x) ∣ (F.restrict (· ∈ H) (phiS K) (cS K)).toPoly := by
    rw [hxs, Finset.sort_toFinset]
    exact prod_X_dvd_restrictSym (· ∈ H) F H (fun i hi => hi) hdiv
  have hne' : (F.restrict (· ∈ H) (phiS K) (cS K)).toPoly ≠ 0 :=
    fun h => hne ((toPoly_restrictSym_eq_zero_iff (· ∈ H) F).mp h)
  have hfin := abstract_hardness (σ := (Fin k → Bool) × Fin (k + 1)) (OnSpine k P)
    (slotC F k P H) (labC F k P H) _ xs hsort (bwdC F k P i0 i1) hG hL hlabs hSV hGU hdiv' hne'
  rw [hxs, Finset.length_sort] at hfin
  simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hfin

end Local

end Formula

end NexusPit
