import NexusPit.Mach2

/-!
NEXUS-PIT — NX-094 (5): makine kapı adımı ve yürütmenin bedeli.

İşlem başı sınır `c` (`MCost.Bnd`) altında:
* `gateM_cost_le`: bir düğüm `≤ c·(H(11s+2) + 20(s+1)⁴)`; `H` vuruş noktası sayısı.
  Vuruş taraması `H·(3n+8s+2)`, ekleme `s`, tarama sınırı `s(s+1)+1`, aralık `s²+2`,
  doğru taraması `(s²+1)(4n+8s²+2)`, son nokta `4n+1` (hepsi `c` ile çarpılır).
* `prepM_cost_le`: bütün ağaç `≤ fsize·c·(H(11s+2) + 20(s+1)⁴ + s + 3)`.
  `arithMC` için (`c = 1`) bu, kesir işlemi sayısının `O(s²H + s⁵)` olduğunu verir.
-/

namespace NexusPit

namespace Formula

section CostAux

theorem mem_le_of_pt {xs : List ℕ} {M : ℕ} (h : ∀ j, pt xs j ≤ M) : ∀ a ∈ xs, a ≤ M := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have := h i
  simpa [pt, List.getD_eq_getElem?_getD, hi] using this

theorem leafVars_of_mem_subs {K : Type*} : ∀ {F H : Formula K}, H ∈ F.subs →
    ∀ j ∈ H.leafVars, j ∈ F.leafVars
  | leaf _ _ _, H, h, j, hj => by simp only [subs, List.mem_singleton] at h; subst h; exact hj
  | const _, H, h, j, hj => by simp only [subs, List.mem_singleton] at h; subst h; exact hj
  | add α β L R, H, h, j, hj => by
      simp only [subs, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact hj
      · exact mem_leafVars_add.mpr (Or.inl (leafVars_of_mem_subs h j hj))
      · exact mem_leafVars_add.mpr (Or.inr (leafVars_of_mem_subs h j hj))
  | mul α β L R, H, h, j, hj => by
      simp only [subs, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact hj
      · exact mem_leafVars_mul.mpr (Or.inl (leafVars_of_mem_subs h j hj))
      · exact mem_leafVars_mul.mpr (Or.inr (leafVars_of_mem_subs h j hj))

/-- Bir formülün alt formülleri için ortak sınırlar. -/
def SubOK (H : Formula ℚ) (B M n s : ℕ) : Prop :=
  Wt H * (M + 1) ^ nLeaves H ≤ B ∧ (∀ j ∈ H.leafVars, j < n) ∧ fsize H ≤ s

theorem subOK_of_mem {F H : Formula ℚ} {B M n s : ℕ} (hF : H ∈ F.subs)
    (hB : Wt F * (M + 1) ^ nLeaves F ≤ B) (hV : ∀ j ∈ F.leafVars, j < n) (hs : fsize F ≤ s) :
    SubOK H B M n s := by
  obtain ⟨w1, w2⟩ := Wt_le_of_mem_subs hF
  refine ⟨le_trans (Nat.mul_le_mul w1 (Nat.pow_le_pow_right (by omega) w2)) hB,
    fun j hj => hV j (leafVars_of_mem_subs hF j hj), le_trans (fsize_le_of_mem_subs hF) hs⟩

end CostAux

section GateCost

variable (mc : MCost) (B M Lab n c : ℕ) (hmc : mc.Bnd B M Lab n c)

include hmc in
theorem scanBoundM_cost (s : ℕ) : ∀ Hs : List (Formula ℚ), (∀ H ∈ Hs, fsize H ≤ s) →
    Hs.length * s ≤ M → (scanBoundM mc Hs).snd ≤ (Hs.length * (s + 1) + 1) * c
  | [], _, _ => by simp [scanBoundM, hmc.step]
  | H :: Hs, hs, hM => by
      have hH := hs H List.mem_cons_self
      have ih := scanBoundM_cost s Hs (fun H' h => hs H' (List.mem_cons_of_mem _ h))
        (le_trans (Nat.mul_le_mul_right _ (by simp)) hM)
      have h1 : nLeaves H ≤ M := by
        have := nLeaves_le_fsize H
        simp only [List.length_cons] at hM
        nlinarith
      have h2 : (scanBoundM mc Hs).fst ≤ M := by
        rw [scanBoundM_fst]
        refine le_trans (scanBound_le Hs s (fun H' h => hs H' (List.mem_cons_of_mem _ h))) ?_
        refine le_trans (Nat.mul_le_mul_right _ (by simp)) hM
      have o1 := hmc.nadd _ _ h1 h2
      have o2 : fsize H * mc.step ≤ s * c := Nat.mul_le_mul hH hmc.step
      simp only [scanBoundM, List.length_cons]
      nlinarith

include hmc in
theorem rangeM_cost (b' : ℕ) (hb : b' ≤ M) : (rangeM mc b').snd ≤ (b' + 2) * c := by
  have h1 := sum_map_le_length mc.cons c (List.range (b' + 1))
    (fun a ha => hmc.cons a (le_trans (Nat.le_of_lt_succ (List.mem_range.mp ha)) hb))
  rw [List.length_range] at h1
  have h2 := hmc.step
  simp only [rangeM]
  nlinarith

include hmc in
theorem hitTestM_cost (s : ℕ) (v : Formula ℚ) (σ h : List ℕ) (hhl : h.length = n)
    (hσl : σ.length = n) (hM : ∀ j, pt h j + pt σ j ≤ M)
    (hv : Wt v * (M + 1) ^ nLeaves v ≤ B) (hvV : ∀ j ∈ v.leafVars, j < n) (hvs : fsize v ≤ s) :
    (hitTestM mc v σ h).snd ≤ c * (3 * n + 8 * s + 2) := by
  have h1 := addPM_cost_le mc B M Lab n c hmc h σ hM
  rw [hhl] at h1
  have hx : ∀ a ∈ (addPM mc h σ).fst, a ≤ M := by
    rw [addPM_fst]
    apply mem_le_of_pt
    intro j
    rw [pt_addP h σ (by rw [hhl, hσl])]
    exact hM j
  have h2 := testM_cost_le mc B M Lab n c hmc _ hx v hvV hv
  have h3 : 8 * fsize v * c ≤ 8 * s * c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hvs)
  have h4 := hmc.step
  simp only [hitTestM]
  nlinarith

include hmc in
theorem lineTestM_cost (s : ℕ) (Qs : List (Formula ℚ)) (σ h : List ℕ) (t : ℕ)
    (hhl : h.length = n) (hσl : σ.length = n) (htM : t ≤ M) (hM : ∀ j, pt σ j + t * pt h j ≤ M)
    (hh : ∀ j, pt h j ≤ M) (hQl : Qs.length ≤ s)
    (hQ : ∀ H ∈ Qs, Wt H * (M + 1) ^ nLeaves H ≤ B ∧ (∀ j ∈ H.leafVars, j < n) ∧ fsize H ≤ s) :
    (lineTestM mc Qs σ h t).snd ≤ c * (4 * n + 8 * s * s + 2) := by
  have h1 := linePM_cost_le mc B M Lab n c hmc t htM σ h hM hh
  rw [hσl] at h1
  have hx : ∀ a ∈ (linePM mc t σ h).fst, a ≤ M := by
    rw [linePM_fst]
    apply mem_le_of_pt
    intro j
    rw [pt_lineP σ h t (by rw [hhl, hσl])]
    exact hM j
  have h2 := allC_snd_le (testM mc (linePM mc t σ h).fst) (8 * s * c) Qs (fun H hH =>
    le_trans (testM_cost_le mc B M Lab n c hmc _ hx H (hQ H hH).2.1 (hQ H hH).1)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hQ H hH).2.2)))
  have h3 : Qs.length * (8 * s * c) ≤ s * (8 * s * c) := Nat.mul_le_mul_right _ hQl
  have h4 := hmc.step
  simp only [lineTestM]
  nlinarith

theorem gate_poly (H s n : ℕ) (hn : n ≤ s) :
    H * (3 * n + 8 * s + 2) + s + (s * (s + 1) + 1) + (s * s + 2) +
      (s * s + 1) * (4 * n + 8 * s * s + 2) + (4 * n + 1) ≤
    H * (11 * s + 2) + 20 * (s + 1) ^ 4 := by
  have h1 : H * (3 * n + 8 * s + 2) ≤ H * (11 * s + 2) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (s * s + 1) * (4 * n) ≤ (s * s + 1) * (4 * s) := Nat.mul_le_mul_left _ (by omega)
  have e : (s + 1) ^ 4 = s * s * s * s + 4 * (s * s * s) + 6 * (s * s) + 4 * s + 1 := by ring
  nlinarith

include hmc in
/-- **Kapı bedeli.** -/
theorem gateM_cost_le (k b s : ℕ) (hn : n ≤ s) (v : Formula ℚ) (σ : List ℕ)
    (Ps : List (Formula ℚ)) (hσl : σ.length = n) (D : ℕ) (hσ : ∀ j, pt σ j ≤ D)
    (hDM : D + s * s * k ≤ M) (hsM : s * s ≤ M)
    (hv : Wt v * (M + 1) ^ nLeaves v ≤ B) (hvV : ∀ j ∈ v.leafVars, j < n) (hvs : fsize v ≤ s)
    (hP : ∀ H ∈ Ps, Wt H * (M + 1) ^ nLeaves H ≤ B ∧ (∀ j ∈ H.leafVars, j < n) ∧ fsize H ≤ s)
    (hlen : Ps.length + 1 ≤ s) :
    (gateM mc (pts k n b) v σ Ps).snd ≤
      c * ((pts k n b).length * (11 * s + 2) + 20 * (s + 1) ^ 4) := by
  have hs1 : 1 ≤ s := by omega
  have hks : k ≤ s * s * k := Nat.le_mul_of_pos_left k (Nat.mul_pos hs1 hs1)
  have hkM : k ≤ M := by omega
  have hQ : ∀ H ∈ Ps ++ [v], Wt H * (M + 1) ^ nLeaves H ≤ B ∧ (∀ j ∈ H.leafVars, j < n) ∧
      fsize H ≤ s := by
    intro H hH
    rcases List.mem_append.mp hH with h | h
    · exact hP H h
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨hv, hvV, hvs⟩
  have hQl : (Ps ++ [v]).length ≤ s := by simp; omega
  have hhit : ∀ h ∈ pts k n b, (hitTestM mc v σ h).snd ≤ c * (3 * n + 8 * s + 2) := by
    intro h hh
    exact hitTestM_cost mc B M Lab n c hmc s v σ h (length_of_mem_pts k n b h hh) hσl
      (fun j => by have := pt_le_of_mem_pts hh j; have := hσ j; omega) hv hvV hvs
  have hf := findC_snd_le (hitTestM mc v σ) (c * (3 * n + 8 * s + 2)) (pts k n b) hhit
  have hpoly := Nat.mul_le_mul_left c (gate_poly (pts k n b).length s n hn)
  rcases hfr : findC (hitTestM mc v σ) (pts k n b) with ⟨_ | h, c1⟩
  · rw [hfr] at hf
    simp only at hf
    simp only [gateM, hfr]
    calc c1 ≤ (pts k n b).length * (c * (3 * n + 8 * s + 2)) := hf
      _ = c * ((pts k n b).length * (3 * n + 8 * s + 2)) := by ring
      _ ≤ c * ((pts k n b).length * (3 * n + 8 * s + 2) + s + (s * (s + 1) + 1) + (s * s + 2) +
          (s * s + 1) * (4 * n + 8 * s * s + 2) + (4 * n + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := hpoly
  · rw [hfr] at hf
    simp only at hf
    have hh : h ∈ pts k n b := mem_of_findC hfr
    have hhl := length_of_mem_pts k n b h hh
    have hB' : scanBound (Ps ++ [v]) ≤ s * s :=
      le_trans (scanBound_le _ s (fun H hH => (hQ H hH).2.2)) (Nat.mul_le_mul_right s hQl)
    have cS := scanBoundM_cost mc B M Lab n c hmc s (Ps ++ [v]) (fun H hH => (hQ H hH).2.2)
      (le_trans (Nat.mul_le_mul_right s hQl) hsM)
    have cS' : (scanBoundM mc (Ps ++ [v])).snd ≤ (s * (s + 1) + 1) * c :=
      le_trans cS (Nat.mul_le_mul_right _ (by nlinarith))
    have cR := rangeM_cost mc B M Lab n c hmc (scanBoundM mc (Ps ++ [v])).fst
      (by rw [scanBoundM_fst]; omega)
    rw [scanBoundM_fst] at cR
    have cR' : (rangeM mc (scanBoundM mc (Ps ++ [v])).fst).snd ≤ (s * s + 2) * c := by
      rw [scanBoundM_fst]
      exact le_trans cR (Nat.mul_le_mul_right _ (by omega))
    have cA : (Ps.length + 1) * mc.step ≤ s * c := Nat.mul_le_mul hlen hmc.step
    have hline : ∀ t ∈ (rangeM mc (scanBoundM mc (Ps ++ [v])).fst).fst,
        (lineTestM mc (Ps ++ [v]) σ h t).snd ≤ c * (4 * n + 8 * s * s + 2) := by
      intro t ht
      simp only [rangeM, scanBoundM_fst, List.mem_range] at ht
      have htss : t ≤ s * s := by omega
      exact lineTestM_cost mc B M Lab n c hmc s (Ps ++ [v]) σ h t hhl hσl (by omega)
        (fun j => by
          have := Nat.mul_le_mul htss (pt_le_of_mem_pts hh j)
          have := hσ j
          omega)
        (fun j => le_trans (pt_le_of_mem_pts hh j) hkM) hQl hQ
    have hg := findC_snd_le (lineTestM mc (Ps ++ [v]) σ h) (c * (4 * n + 8 * s * s + 2))
      (rangeM mc (scanBoundM mc (Ps ++ [v])).fst).fst hline
    have hglen : (rangeM mc (scanBoundM mc (Ps ++ [v])).fst).fst.length ≤ s * s + 1 := by
      simp only [rangeM, scanBoundM_fst, List.length_range]
      omega
    have hg' := le_trans hg (Nat.mul_le_mul_right _ hglen)
    rcases hgr : findC (lineTestM mc (Ps ++ [v]) σ h)
        (rangeM mc (scanBoundM mc (Ps ++ [v])).fst).fst with ⟨_ | t, c2⟩
    · rw [hgr] at hg'
      simp only at hg'
      simp only [gateM, hfr, hgr]
      nlinarith
    · rw [hgr] at hg'
      simp only at hg'
      have ht : t ∈ (rangeM mc (scanBoundM mc (Ps ++ [v])).fst).fst := mem_of_findC hgr
      simp only [rangeM, scanBoundM_fst, List.mem_range] at ht
      have htss : t ≤ s * s := by omega
      have cL := linePM_cost_le mc B M Lab n c hmc t (by omega) σ h
        (fun j => by
          have := Nat.mul_le_mul htss (pt_le_of_mem_pts hh j)
          have := hσ j
          omega)
        (fun j => le_trans (pt_le_of_mem_pts hh j) hkM)
      rw [hσl] at cL
      simp only [gateM, hfr, hgr]
      nlinarith

end GateCost

section PrepCost

/-- Düğüm başına bedel çarpanı. -/
def nodeB (H s : ℕ) : ℕ := H * (11 * s + 2) + 20 * (s + 1) ^ 4 + s + 3

/-- **Makine yürütmesinin bedeli.** -/
theorem prepM_cost_le (mc : MCost) (B M Lab n c : ℕ) (hmc : mc.Bnd B M Lab n c) (k b s : ℕ)
    (F : Formula ℚ) (hn : n ≤ s) (hFs : fsize F ≤ s)
    (hB : Wt F * (M + 1) ^ nLeaves F ≤ B) (hV : ∀ j ∈ F.leafVars, j < n)
    (hM : s * s * s * k + s * s ≤ M) :
    ∀ (G : Formula ℚ) (σ : List ℕ) (Ps : List (Formula ℚ)) (u : ℕ), G ∈ F.subs →
      (∀ H ∈ Ps, H ∈ F.subs) → σ.length = n → (∀ j, pt σ j ≤ u * (s * s * k)) →
      Ps.length ≤ u → u + fsize G ≤ s →
      (prepM mc (pts k n b) G σ Ps).snd ≤ fsize G * (c * nodeB (pts k n b).length s)
  | const c', σ, Ps, u, hG, _, _, _, _, _ => by
      obtain ⟨hGB, -, -⟩ := subOK_of_mem hG hB hV hFs
      change wt c' * (M + 1) ^ 0 ≤ B at hGB
      simp only [pow_zero, mul_one] at hGB
      have o1 := hmc.step
      have o2 := hmc.ofRat c' hGB
      have o3 := hmc.zero (qrat c') (by rw [W_qrat]; exact hGB)
      have h3 : c * 3 ≤ c * nodeB (pts k n b).length s :=
        Nat.mul_le_mul_left _ (by unfold nodeB; omega)
      simp only [prepM, fsize]
      omega
  | leaf i a b', σ, Ps, u, hG, hPs, hσl, hσ, hPl, hu => by
      have hf1 : fsize (leaf i a b' : Formula ℚ) = 1 := rfl
      rw [hf1] at hu ⊢
      obtain ⟨hvB, hvV, hvs⟩ := subOK_of_mem hG hB hV hFs
      have hg := gateM_cost_le mc B M Lab n c hmc k b s hn (leaf i a b') σ Ps hσl
        (u * (s * s * k)) hσ (by
          have : u * (s * s * k) + s * s * k ≤ s * (s * s * k) := mul_add_le_of_succ_le hu
          have e : s * (s * s * k) = s * s * s * k := by ring
          omega) (by omega) hvB hvV hvs
        (fun H hH => subOK_of_mem (hPs H hH) hB hV hFs) (by omega)
      have hA : (Ps.length + 1) * mc.step ≤ s * c := Nat.mul_le_mul (by omega) hmc.step
      have hst := hmc.step
      have e : c * nodeB (pts k n b).length s =
          c * ((pts k n b).length * (11 * s + 2) + 20 * (s + 1) ^ 4) + s * c + 3 * c := by
        unfold nodeB
        ring
      rcases hgr : gateM mc (pts k n b) (leaf i a b') σ Ps with ⟨_ | σ', cg⟩
      · rw [hgr] at hg
        simp only at hg
        simp only [prepM, hgr]
        omega
      · rw [hgr] at hg
        simp only at hg
        simp only [prepM, hgr]
        omega
  | add α β L R, σ, Ps, u, hG, hPs, hσl, hσ, hPl, hu => by
      have hfG : fsize (add α β L R) = fsize L + fsize R + 1 := rfl
      have hLs : L ∈ F.subs := subs_trans hG (by simp [subs, mem_subs_self])
      have hRs : R ∈ F.subs := subs_trans hG (by simp [subs, mem_subs_self])
      have cL := prepM_cost_le mc B M Lab n c hmc k b s F hn hFs hB hV hM L σ Ps u hLs hPs hσl
        hσ hPl (by omega)
      obtain ⟨l1, l2, EL, hEL1, hEL2, hEL3⟩ := prep3_struct k b n s L σ Ps u hσl hσ
        (fun H hH => (subOK_of_mem (hPs H hH) hB hV hFs).2.2) hPl (by omega)
      have hPsL : ∀ H ∈ (prep3 k b n L σ Ps).prot, H ∈ F.subs := by
        intro H hH
        rw [hEL1] at hH
        rcases List.mem_append.mp hH with h | h
        · exact hPs H h
        · exact subs_trans hLs (hEL2 H h)
      have cR := prepM_cost_le mc B M Lab n c hmc k b s F hn hFs hB hV hM R
        (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot (u + fsize L) hRs hPsL l1 l2
        (by rw [hEL1, List.length_append]; omega) (by omega)
      obtain ⟨r1, r2, ER, hER1, hER2, hER3⟩ := prep3_struct k b n s R (prep3 k b n L σ Ps).pt
        (prep3 k b n L σ Ps).prot (u + fsize L) l1 l2
        (fun H hH => (subOK_of_mem (hPsL H hH) hB hV hFs).2.2)
        (by rw [hEL1, List.length_append]; omega) (by omega)
      have hPsR : ∀ H ∈ (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).prot,
          H ∈ F.subs := by
        intro H hH
        rw [hER1] at hH
        rcases List.mem_append.mp hH with h | h
        · exact hPsL H h
        · exact subs_trans hRs (hER2 H h)
      have hlenR : (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).prot.length
          + 1 ≤ s := by
        rw [hER1, List.length_append, hEL1, List.length_append]
        omega
      obtain ⟨hvB, hvV, hvs⟩ := subOK_of_mem hG hB hV hFs
      have hg := gateM_cost_le mc B M Lab n c hmc k b s hn (add α β L R)
        (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).pt
        (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).prot r1
        ((u + fsize L + fsize R) * (s * s * k)) r2 (by
          have : (u + fsize L + fsize R) * (s * s * k) + s * s * k ≤ s * (s * s * k) :=
            mul_add_le_of_succ_le (by omega)
          have e : s * (s * s * k) = s * s * s * k := by ring
          omega) (by omega) hvB hvV hvs
        (fun H hH => subOK_of_mem (hPsR H hH) hB hV hFs) hlenR
      have hA : ((prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).prot.length
          + 1) * mc.step ≤ s * c := Nat.mul_le_mul hlenR hmc.step
      have hst := hmc.step
      have e : (fsize L + fsize R + 1) * (c * nodeB (pts k n b).length s) =
          fsize L * (c * nodeB (pts k n b).length s) + fsize R * (c * nodeB (pts k n b).length s) +
          (c * ((pts k n b).length * (11 * s + 2) + 20 * (s + 1) ^ 4) + s * c + 3 * c) := by
        unfold nodeB
        ring
      simp only [prepM]
      rw [prepM_fst, prepM_fst]
      rcases hgr : gateM mc (pts k n b) (add α β L R)
          (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).pt
          (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).prot
        with ⟨_ | σ', cg⟩
      · rw [hgr] at hg
        simp only at hg
        dsimp only
        rw [hfG]
        omega
      · rw [hgr] at hg
        simp only at hg
        dsimp only
        rw [hfG]
        omega
  | mul α β L R, σ, Ps, u, hG, hPs, hσl, hσ, hPl, hu => by
      have hfG : fsize (mul α β L R) = fsize L + fsize R + 1 := rfl
      have hLs : L ∈ F.subs := subs_trans hG (by simp [subs, mem_subs_self])
      have hRs : R ∈ F.subs := subs_trans hG (by simp [subs, mem_subs_self])
      have cL := prepM_cost_le mc B M Lab n c hmc k b s F hn hFs hB hV hM L σ Ps u hLs hPs hσl
        hσ hPl (by omega)
      obtain ⟨l1, l2, EL, hEL1, hEL2, hEL3⟩ := prep3_struct k b n s L σ Ps u hσl hσ
        (fun H hH => (subOK_of_mem (hPs H hH) hB hV hFs).2.2) hPl (by omega)
      have hPsL : ∀ H ∈ (prep3 k b n L σ Ps).prot, H ∈ F.subs := by
        intro H hH
        rw [hEL1] at hH
        rcases List.mem_append.mp hH with h | h
        · exact hPs H h
        · exact subs_trans hLs (hEL2 H h)
      have cR := prepM_cost_le mc B M Lab n c hmc k b s F hn hFs hB hV hM R
        (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot (u + fsize L) hRs hPsL l1 l2
        (by rw [hEL1, List.length_append]; omega) (by omega)
      obtain ⟨r1, r2, ER, hER1, hER2, hER3⟩ := prep3_struct k b n s R (prep3 k b n L σ Ps).pt
        (prep3 k b n L σ Ps).prot (u + fsize L) l1 l2
        (fun H hH => (subOK_of_mem (hPsL H hH) hB hV hFs).2.2)
        (by rw [hEL1, List.length_append]; omega) (by omega)
      have hPsR : ∀ H ∈ (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).prot,
          H ∈ F.subs := by
        intro H hH
        rw [hER1] at hH
        rcases List.mem_append.mp hH with h | h
        · exact hPsL H h
        · exact subs_trans hRs (hER2 H h)
      have hlenR : (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).prot.length
          + 1 ≤ s := by
        rw [hER1, List.length_append, hEL1, List.length_append]
        omega
      obtain ⟨hvB, hvV, hvs⟩ := subOK_of_mem hG hB hV hFs
      have hg := gateM_cost_le mc B M Lab n c hmc k b s hn (mul α β L R)
        (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).pt
        (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).prot r1
        ((u + fsize L + fsize R) * (s * s * k)) r2 (by
          have : (u + fsize L + fsize R) * (s * s * k) + s * s * k ≤ s * (s * s * k) :=
            mul_add_le_of_succ_le (by omega)
          have e : s * (s * s * k) = s * s * s * k := by ring
          omega) (by omega) hvB hvV hvs
        (fun H hH => subOK_of_mem (hPsR H hH) hB hV hFs) hlenR
      have hA : ((prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).prot.length
          + 1) * mc.step ≤ s * c := Nat.mul_le_mul hlenR hmc.step
      have hst := hmc.step
      have e : (fsize L + fsize R + 1) * (c * nodeB (pts k n b).length s) =
          fsize L * (c * nodeB (pts k n b).length s) + fsize R * (c * nodeB (pts k n b).length s) +
          (c * ((pts k n b).length * (11 * s + 2) + 20 * (s + 1) ^ 4) + s * c + 3 * c) := by
        unfold nodeB
        ring
      simp only [prepM]
      rw [prepM_fst, prepM_fst]
      rcases hgr : gateM mc (pts k n b) (mul α β L R)
          (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).pt
          (prep3 k b n R (prep3 k b n L σ Ps).pt (prep3 k b n L σ Ps).prot).prot
        with ⟨_ | σ', cg⟩
      · rw [hgr] at hg
        simp only at hg
        dsimp only
        rw [hfG]
        omega
      · rw [hgr] at hg
        simp only at hg
        dsimp only
        rw [hfG]
        omega

end PrepCost

end Formula

end NexusPit
