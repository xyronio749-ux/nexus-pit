import NexusPit.Mach4

/-!
NEXUS-PIT — NX-094 (7): ön işlemenin bedeli ve bütün çalıştırmanın genel bedel teoremi.

İşlem başı sınır `c` (`MCost.Bnd B M Lab n c`, `n` = değişken sayısı) altında
`pitM_cost_le`: toplam bedel `≤ c · totB s n k b H`, burada `s` düğüm sayısı, `k` okuma sınırı,
`b = N_eff − 1`, `H` vuruş noktası sayısı.
-/

namespace NexusPit

namespace Formula

section PreCost

variable (mc : MCost) (B M Lab n c : ℕ) (hmc : mc.Bnd B M Lab n c)

include hmc in
theorem labelsM_cost (s : ℕ) : ∀ F : Formula ℚ, nLeaves F ≤ s → (∀ j ∈ F.leafVars, j ≤ Lab) →
    (labelsM mc F).snd ≤ fsize F * ((s + 2) * c)
  | leaf i _ _, _, hL => by
      have o1 := hmc.step
      have o2 := hmc.lab i (hL i (by simp [mem_leafVars', leafList]))
      simp only [labelsM, fsize]
      nlinarith
  | const _, _, _ => by
      have o1 := hmc.step
      simp only [labelsM, fsize]
      nlinarith
  | add α β L R, hs, hL => by
      have h1 : nLeaves L ≤ s := by rw [nLeaves_add] at hs; omega
      have h2 : nLeaves R ≤ s := by rw [nLeaves_add] at hs; omega
      have cL := labelsM_cost s L h1 (fun j hj => hL j (mem_leafVars_add.mpr (Or.inl hj)))
      have cR := labelsM_cost s R h2 (fun j hj => hL j (mem_leafVars_add.mpr (Or.inr hj)))
      have o1 := hmc.step
      have o2 : (labelsM mc L).fst.length * mc.step ≤ s * c := by
        rw [labelsM_fst, length_labels]
        exact Nat.mul_le_mul h1 hmc.step
      simp only [labelsM, fsize]
      nlinarith
  | mul α β L R, hs, hL => by
      have h1 : nLeaves L ≤ s := by rw [nLeaves_mul] at hs; omega
      have h2 : nLeaves R ≤ s := by rw [nLeaves_mul] at hs; omega
      have cL := labelsM_cost s L h1 (fun j hj => hL j (mem_leafVars_mul.mpr (Or.inl hj)))
      have cR := labelsM_cost s R h2 (fun j hj => hL j (mem_leafVars_mul.mpr (Or.inr hj)))
      have o1 := hmc.step
      have o2 : (labelsM mc L).fst.length * mc.step ≤ s * c := by
        rw [labelsM_fst, length_labels]
        exact Nat.mul_le_mul h1 hmc.step
      simp only [labelsM, fsize]
      nlinarith

include hmc in
theorem memCost_le (j : ℕ) (hj : j ≤ Lab) (acc : List ℕ) (hacc : ∀ e ∈ acc, e ≤ Lab) :
    memCost mc j acc ≤ acc.length * (2 * c) :=
  sum_map_le_length _ _ acc (fun e he => by
    have := hmc.cmp j e hj (hacc e he)
    have := hmc.step
    omega)

include hmc in
theorem uniqM_cost (ℓ : ℕ) : ∀ acc js : List ℕ, (∀ j ∈ acc, j ≤ Lab) → (∀ j ∈ js, j ≤ Lab) →
    acc.length + js.length ≤ ℓ → (uniqM mc acc js).snd ≤ (js.length * (3 * ℓ + 3) + 1) * c
  | acc, [], _, _, _ => by simp [uniqM, hmc.step]
  | acc, j :: js, ha, hj, hl => by
      have hjL := hj j List.mem_cons_self
      have ha' : ∀ e ∈ (if j ∈ acc then acc else acc ++ [j]), e ≤ Lab := by
        intro e he
        split_ifs at he
        · exact ha e he
        · rcases List.mem_append.mp he with h | h
          · exact ha e h
          · rw [List.mem_singleton] at h
            rw [h]
            exact hjL
      have hl' : (if j ∈ acc then acc else acc ++ [j]).length + js.length ≤ ℓ := by
        simp only [List.length_cons] at hl
        split_ifs
        · omega
        · simp only [List.length_append, List.length_singleton]
          omega
      have ih := uniqM_cost ℓ _ js ha' (fun e he => hj e (List.mem_cons_of_mem _ he)) hl'
      have m1 := memCost_le mc B M Lab n c hmc j hjL acc ha
      have m2 : acc.length * (2 * c) ≤ ℓ * (2 * c) :=
        Nat.mul_le_mul_right _ (by simp only [List.length_cons] at hl; omega)
      have o1 := hmc.step
      have o2 := hmc.lab j hjL
      have o3 : (acc.length + 1) * mc.step ≤ ℓ * c :=
        Nat.mul_le_mul (by simp only [List.length_cons] at hl; omega) hmc.step
      simp only [uniqM, List.length_cons]
      by_cases hja : j ∈ acc
      · simp only [hja, ↓reduceIte] at ih ⊢
        nlinarith
      · simp only [hja, ↓reduceIte] at ih ⊢
        nlinarith

include hmc in
theorem relabelM_cost (L : List ℕ) (hLab : ∀ e ∈ L, e ≤ Lab) (hLM : L.length ≤ M) :
    ∀ F : Formula ℚ, (∀ j ∈ F.leafVars, j ≤ Lab) →
      (relabelM mc L F).snd ≤ fsize F * ((2 * L.length + 2) * c)
  | leaf i a b, hF => by
      have hi := hF i (by simp [mem_leafVars', leafList])
      have m1 := memCost_le mc B M Lab n c hmc i hi L hLab
      have o1 := hmc.step
      have o2 := hmc.cons (L.idxOf i) (le_trans List.idxOf_le_length hLM)
      simp only [relabelM, idxCost, fsize]
      nlinarith
  | const _, _ => by
      have o1 := hmc.step
      simp only [relabelM, fsize]
      nlinarith
  | add α β F₁ F₂, hF => by
      have c1 := relabelM_cost L hLab hLM F₁ (fun j hj => hF j (mem_leafVars_add.mpr (Or.inl hj)))
      have c2 := relabelM_cost L hLab hLM F₂ (fun j hj => hF j (mem_leafVars_add.mpr (Or.inr hj)))
      have o1 := hmc.step
      simp only [relabelM, fsize]
      nlinarith
  | mul α β F₁ F₂, hF => by
      have c1 := relabelM_cost L hLab hLM F₁ (fun j hj => hF j (mem_leafVars_mul.mpr (Or.inl hj)))
      have c2 := relabelM_cost L hLab hLM F₂ (fun j hj => hF j (mem_leafVars_mul.mpr (Or.inr hj)))
      have o1 := hmc.step
      simp only [relabelM, fsize]
      nlinarith

include hmc in
theorem readsM_cost (i : ℕ) (hi : i ≤ Lab) : ∀ G : Formula ℚ, (∀ j ∈ G.leafVars, j ≤ Lab) →
    nLeaves G ≤ M → (readsM mc i G).snd ≤ fsize G * (2 * c)
  | leaf j _ _, hG, _ => by
      have o1 := hmc.step
      have o2 := hmc.cmp i j hi (hG j (by simp [mem_leafVars', leafList]))
      simp only [readsM, fsize]
      omega
  | const _, _, _ => by
      have o1 := hmc.step
      simp only [readsM, fsize]
      omega
  | add α β L R, hG, hM => by
      have hL : nLeaves L ≤ M := by rw [nLeaves_add] at hM; omega
      have hR : nLeaves R ≤ M := by rw [nLeaves_add] at hM; omega
      have c1 := readsM_cost i hi L (fun j hj => hG j (mem_leafVars_add.mpr (Or.inl hj))) hL
      have c2 := readsM_cost i hi R (fun j hj => hG j (mem_leafVars_add.mpr (Or.inr hj))) hR
      have o1 := hmc.step
      have o2 := hmc.nadd (readsM mc i L).fst (readsM mc i R).fst
        (by rw [readsM_fst]; exact le_trans (reads_le_nLeaves i L) hL)
        (by rw [readsM_fst]; exact le_trans (reads_le_nLeaves i R) hR)
      simp only [readsM, fsize]
      nlinarith
  | mul α β L R, hG, hM => by
      have hL : nLeaves L ≤ M := by rw [nLeaves_mul] at hM; omega
      have hR : nLeaves R ≤ M := by rw [nLeaves_mul] at hM; omega
      have c1 := readsM_cost i hi L (fun j hj => hG j (mem_leafVars_mul.mpr (Or.inl hj))) hL
      have c2 := readsM_cost i hi R (fun j hj => hG j (mem_leafVars_mul.mpr (Or.inr hj))) hR
      have o1 := hmc.step
      have o2 := hmc.nadd (readsM mc i L).fst (readsM mc i R).fst
        (by rw [readsM_fst]; exact le_trans (reads_le_nLeaves i L) hL)
        (by rw [readsM_fst]; exact le_trans (reads_le_nLeaves i R) hR)
      simp only [readsM, fsize]
      nlinarith

include hmc in
theorem kOfAux_cost (G : Formula ℚ) (hG : ∀ j ∈ G.leafVars, j ≤ Lab) (hM : nLeaves G ≤ M)
    (hLab : nLeaves G ≤ Lab) : ∀ (l : List ℕ) (m : ℕ), m ≤ nLeaves G → (∀ i ∈ l, i ≤ Lab) →
      (kOfAux mc G l m).snd ≤ (l.length * (2 * fsize G + 2) + 1) * c
  | [], _, _, _ => by simp [kOfAux, hmc.step]
  | i :: l, m, hm, hl => by
      have hi := hl i List.mem_cons_self
      have hr : (readsM mc i G).fst ≤ nLeaves G := by
        rw [readsM_fst]
        exact reads_le_nLeaves i G
      have ih := kOfAux_cost G hG hM hLab l (max m (readsM mc i G).fst) (max_le hm hr)
        (fun i' h => hl i' (List.mem_cons_of_mem _ h))
      have c1 := readsM_cost mc B M Lab n c hmc i hi G hG hM
      have o1 := hmc.cmp m _ (le_trans hm hLab) (le_trans hr hLab)
      have o2 := hmc.step
      simp only [kOfAux, List.length_cons]
      nlinarith

include hmc in
theorem neffM_cost (k : ℕ) (h1 : n + 1 ≤ M) (h2 : (n + 1) * (n + 1) ≤ Lab) (h3 : n + 1 ≤ Lab) :
    (neffM mc k n).snd ≤ ((k + 6) * (n + 1) * 2 + 1) * c := by
  have s1 := satNK_steps_le k (n + 1)
  have o1 := hmc.nmul (n + 1) (n + 1) h1 h1
  have o2 := hmc.cmp ((n + 1) * (n + 1)) (n + 1) h2 h3
  have o3 := hmc.step
  have e : (satNKC k (n + 1)).snd * (mc.nmul (n + 1) (n + 1) + mc.cmp ((n + 1) * (n + 1)) (n + 1))
      ≤ (k + 6) * (n + 1) * (2 * c) := Nat.mul_le_mul s1 (by omega)
  simp only [neffM]
  nlinarith

theorem pow_add_le_pow_succ (Z d b : ℕ) : Z ^ (b + 1) + d * Z ^ b ≤ (Z + d) ^ (b + 1) := by
  calc Z ^ (b + 1) + d * Z ^ b = Z ^ b * (Z + d) := by ring
    _ ≤ (Z + d) ^ b * (Z + d) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (Z + d) ^ (b + 1) := by ring

include hmc in
theorem ptsM_cost (k : ℕ) (hk : k ≤ M) : ∀ m b, (ptsM mc k m b).snd ≤
    5 * (m + 1) * (k + 1) * c * ((m + 1) * (k + 1) + 1) ^ b
  | 0, b => by
      have o := hmc.step
      have h1 : 1 ≤ ((0 + 1) * (k + 1) + 1) ^ b := Nat.one_le_pow _ _ (by omega)
      have a1 : c ≤ 5 * (0 + 1) * (k + 1) * c := Nat.le_mul_of_pos_left c (by positivity)
      have a2 : 5 * (0 + 1) * (k + 1) * c ≤
          5 * (0 + 1) * (k + 1) * c * ((0 + 1) * (k + 1) + 1) ^ b := Nat.le_mul_of_pos_right _ h1
      simp only [ptsM]
      omega
  | m + 1, 0 => by
      have ih := ptsM_cost k hk m 0
      have hl : (ptsM mc k m 0).fst.length ≤ 1 := by
        rw [ptsM_fst]
        simpa using length_pts_le k m 0
      have o1 := hmc.step
      have o2 := hmc.cons 0 (Nat.zero_le _)
      have o3 : (ptsM mc k m 0).fst.length * (mc.cons 0 + mc.step) ≤ 1 * (2 * c) :=
        Nat.mul_le_mul hl (by omega)
      simp only [ptsM, pow_zero, mul_one] at ih ⊢
      nlinarith
  | m + 1, b' + 1 => by
      have ih1 := ptsM_cost k hk m (b' + 1)
      have ih2 := ptsM_cost k hk m b'
      set X := (m + 1) * (k + 1) with hX
      set Z := X + 1 with hZ
      set Z' := (m + 1 + 1) * (k + 1) + 1 with hZ'
      have hZZ : Z' = Z + (k + 1) := by rw [hZ', hZ, hX]; ring
      have hP1 : (ptsM mc k m (b' + 1)).fst.length ≤ X ^ (b' + 1) := by
        rw [ptsM_fst]
        exact length_pts_le k m (b' + 1)
      have hP2 : (ptsM mc k m b').fst.length ≤ X ^ b' := by
        rw [ptsM_fst]
        exact length_pts_le k m b'
      have hsum : ((List.range k).map (fun a =>
          (ptsM mc k m b').fst.length * (mc.cons (a + 1) + mc.step))).sum ≤
          k * ((ptsM mc k m b').fst.length * (2 * c)) := by
        have := sum_map_le_length (fun a => (ptsM mc k m b').fst.length *
          (mc.cons (a + 1) + mc.step)) ((ptsM mc k m b').fst.length * (2 * c)) (List.range k)
          (fun a ha => Nat.mul_le_mul_left _ (by
            have := hmc.cons (a + 1) (by have := List.mem_range.mp ha; omega)
            have := hmc.step
            omega))
        simpa using this
      have o1 := hmc.step
      have o2 := hmc.cons 0 (Nat.zero_le _)
      have hXZ : X ≤ Z' := by omega
      have hXb : X ^ b' ≤ Z' ^ b' := Nat.pow_le_pow_left hXZ _
      have hgrow := pow_add_le_pow_succ Z (k + 1) b'
      rw [← hZZ] at hgrow
      have hZb : Z ^ b' ≤ (k + 1) * Z ^ b' := Nat.le_mul_of_pos_left _ (by omega)
      have hrem : 3 * X ^ (b' + 1) + 2 * k * X ^ b' + 2 ≤ 5 * (k + 1) * Z' ^ (b' + 1) := by
        have h1 : X ^ (b' + 1) = X * X ^ b' := by ring
        have h2 : Z' ^ (b' + 1) = Z' * Z' ^ b' := by ring
        have h3 : 1 ≤ Z' ^ b' := Nat.one_le_pow _ _ (by omega)
        rw [h1, h2]
        have p1 : X * X ^ b' ≤ Z' * Z' ^ b' := Nat.mul_le_mul hXZ hXb
        have p2 : X ^ b' ≤ Z' * Z' ^ b' := le_trans hXb (Nat.le_mul_of_pos_left _ (by omega))
        have p2k : k * X ^ b' ≤ k * (Z' * Z' ^ b') := Nat.mul_le_mul_left k p2
        have p3 : 1 ≤ Z' * Z' ^ b' := Nat.mul_pos (by omega) h3
        nlinarith
      simp only [ptsM]
      have A1 : (ptsM mc k m (b' + 1)).fst.length * (mc.cons 0 + mc.step) ≤
          2 * c * X ^ (b' + 1) := by
        calc _ ≤ X ^ (b' + 1) * (2 * c) := Nat.mul_le_mul hP1 (by omega)
          _ = _ := by ring
      have A2 : k * ((ptsM mc k m b').fst.length * (2 * c)) ≤ 2 * c * (k * X ^ b') := by
        calc _ ≤ k * (X ^ b' * (2 * c)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hP2)
          _ = _ := by ring
      have A3 : ((ptsM mc k m (b' + 1)).fst.length + 1) * mc.step ≤ c * (X ^ (b' + 1) + 1) := by
        calc _ ≤ (X ^ (b' + 1) + 1) * c := Nat.mul_le_mul (by omega) hmc.step
          _ = _ := by ring
      have A4 : c * (3 * X ^ (b' + 1) + 2 * k * X ^ b' + 2) ≤ c * (5 * (k + 1) * Z' ^ (b' + 1)) :=
        Nat.mul_le_mul_left _ hrem
      have A5 : 5 * (m + 1) * (k + 1) * c * Z ^ (b' + 1) + 5 * (m + 1) * (k + 1) * c * Z ^ b' ≤
          5 * (m + 1) * (k + 1) * c * Z' ^ (b' + 1) := by
        have := Nat.mul_le_mul_left (5 * (m + 1) * (k + 1) * c)
          (le_trans (Nat.add_le_add_left hZb _) hgrow)
        nlinarith
      nlinarith

include hmc in
theorem replicateM_cost (k : ℕ) : (replicateM mc k).snd ≤ (2 * k + 1) * c := by
  have o1 := hmc.step
  have o2 := hmc.cons 0 (Nat.zero_le _)
  simp only [replicateM]
  nlinarith

end PreCost

end Formula

end NexusPit
