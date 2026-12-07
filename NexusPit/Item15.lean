import NexusPit.Item14

/-!
NEXUS-PIT — NX-095: bütün girdilerde çalışan karar prosedürü.

`pitK mc k₀ F`: önce okuma sınırını sayar; `F` read-`k₀` değilse reddeder, ise standart makine
algoritmasını (`pitM`) çalıştırır. Bu, dil
`L_{k₀} = {F : Formula ℚ | F.ReadK k₀ ∧ F.toPoly = 0}`
için karar prosedürüdür.

* `pitK_correct`: `(pitK mc k₀ F).fst = true ↔ F.ReadK k₀ ∧ F.toPoly = 0` (her `mc`, her `F`).
* `pitK_poly`: her sabit `k₀` için `∃ C e`, BÜTÜN `F` için
  `(pitK stdMC k₀ F).snd ≤ C·(inSize F + 1)^e` (read-k olmayan girdiler dahil).

Kabul dalında ön işleme `pitM` içinde yeniden yapılır; bedel iki kez sayılır (uygulamanın
gerçekten yaptığı iş budur).
-/

namespace NexusPit

namespace Formula

section Decider

/-- **`L_{k₀}` karar prosedürü** (bedeliyle). -/
def pitK (mc : MCost) (k₀ : ℕ) (F : Formula ℚ) : Bool × ℕ :=
  let lb := labelsM mc F
  let U := uniqM mc [] lb.fst
  let G := relabelM mc U.fst F
  let K := kOfM mc G.fst U.fst.length
  if K.fst ≤ k₀ then
    ((pitM mc F).fst, lb.snd + U.snd + G.snd + K.snd + mc.cmp K.fst k₀ + (pitM mc F).snd)
  else
    (false, lb.snd + U.snd + G.snd + K.snd + mc.cmp K.fst k₀)

theorem pitK_kfst (mc : MCost) (F : Formula ℚ) :
    (kOfM mc (relabelM mc (uniqM mc [] (labelsM mc F).fst).fst F).fst
      (uniqM mc [] (labelsM mc F).fst).fst.length).fst = kStd F := by
  simp only [labelsM_fst, uniqM_fst, relabelM_fst, kOfM_fst]
  rfl

/-- Okuma sınırı, sayılan `k` ile aynıdır. -/
theorem readK_iff_kStd (F : Formula ℚ) (k₀ : ℕ) : F.ReadK k₀ ↔ kStd F ≤ k₀ := by
  constructor
  · exact kStd_le F k₀
  · intro hk j
    by_cases hj : j ∈ F.leafVars
    · have hG : (GOf F).ReadK (kStd F) := readK_kOf _ _ (std_vars F)
      have h1 := hG ((uniq [] (labels F)).idxOf j)
      unfold GOf at h1
      rw [reads_relabel] at h1
      have h2 : F.reads j ≤ F.leafList.countP
          (fun u => decide ((uniq [] (labels F)).idxOf u.2 = (uniq [] (labels F)).idxOf j)) := by
        rw [reads_eq_countP]
        apply List.countP_mono_left
        intro u _ hu
        simp only [decide_eq_true_eq] at hu ⊢
        rw [hu]
      omega
    · rw [reads_eq_zero_of_not_mem hj]
      exact Nat.zero_le _

/-- **Karar prosedürünün doğruluğu (bütün girdiler).** -/
theorem pitK_correct (mc : MCost) (k₀ : ℕ) (F : Formula ℚ) :
    (pitK mc k₀ F).fst = true ↔ F.ReadK k₀ ∧ F.toPoly = 0 := by
  rw [readK_iff_kStd]
  unfold pitK
  dsimp only
  rw [pitK_kfst]
  by_cases hk : kStd F ≤ k₀
  · simp only [hk, ↓reduceIte, true_and]
    exact pitM_correct mc F
  · simp only [hk, ↓reduceIte, false_and, Bool.false_eq_true]

end Decider

section DeciderCost

theorem bStd_le' (F : Formula ℚ) (k₀ : ℕ) (hk : kStd F ≤ k₀) : bStd F ≤ E0 k₀ := by
  have h1 := neff_le (kStd F) (nOf F)
  have h2 : NK (kStd F) ≤ E0 k₀ :=
    Finset.single_le_sum (f := fun k' => NK k') (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  unfold bStd
  omega

theorem cStd_le' (F : Formula ℚ) (k₀ : ℕ) (hk' : kStd F ≤ k₀) :
    cStd F ≤ (12 * k₀ + 59) ^ 2 * (inSize F + 1) ^ 8 := by
  set P := inSize F + 1 with hP
  have hP1 : 1 ≤ P := by omega
  have hsP : fsize F + 1 ≤ P := by unfold inSize at hP; omega
  have hcP : coefBits F ≤ P := by unfold inSize at hP; omega
  have hlP : labBits F ≤ P := by unfold inSize at hP; omega
  have hn := nOf_le F
  have hPP3 : P ^ 3 ≤ P ^ 4 := Nat.pow_le_pow_right hP1 (by norm_num)
  have hP4 : 1 ≤ P ^ 4 := Nat.one_le_pow _ _ hP1
  have hPle4 : P ≤ P ^ 4 := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 4 := Nat.pow_le_pow_right hP1 (by norm_num)
  have hM : MStd F ≤ (k₀ + 2) * P ^ 3 := by
    unfold MStd
    have a1 : (fsize F + 1) ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left hsP 3
    have a2 : (fsize F + 1) ^ 2 ≤ P ^ 3 :=
      le_trans (Nat.pow_le_pow_left hsP 2) (Nat.pow_le_pow_right hP1 (by norm_num))
    have a3 : (fsize F + 1) ^ 3 * (kStd F + 1) ≤ P ^ 3 * (k₀ + 1) :=
      Nat.mul_le_mul a1 (by omega)
    nlinarith
  have sB : Nat.size (BStd F) ≤ coefBits F + fsize F * (MStd F + 1) + 1 := by
    unfold BStd
    have h1 := size_mul_le (Wt F) ((MStd F + 1) ^ fsize F)
    have h2 := size_Wt_le F
    have h3 := size_pow_le (MStd F + 1) (fsize F)
    have h4 : fsize F * Nat.size (MStd F + 1) ≤ fsize F * (MStd F + 1) :=
      Nat.mul_le_mul_left _ (size_le_self _)
    omega
  have sL : Nat.size (LabStd F) ≤ labBits F + MStd F + 1 := by
    unfold LabStd
    have h1 := size_add_le (maxLab F) (MStd F)
    have h2 := size_maxLab_le F
    have h3 := size_le_self (MStd F)
    omega
  have sS : Nat.size (BStd F + MStd F + LabStd F) ≤ (3 * k₀ + 13) * P ^ 4 := by
    have h1 := size_add_le (BStd F + MStd F) (LabStd F)
    have h2 := size_add_le (BStd F) (MStd F)
    have h3 := size_le_self (MStd F)
    have h4 : fsize F * (MStd F + 1) ≤ P * ((k₀ + 2) * P ^ 3 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h5 : P * ((k₀ + 2) * P ^ 3 + 1) = (k₀ + 2) * P ^ 4 + P := by ring
    have h6 : (k₀ + 2) * P ^ 3 ≤ (k₀ + 2) * P ^ 4 := Nat.mul_le_mul_left _ hPP3
    nlinarith
  unfold cStd
  have hin : 4 * Nat.size (BStd F + MStd F + LabStd F) + nOf F + 6 ≤ (12 * k₀ + 59) * P ^ 4 := by
    nlinarith
  calc (4 * Nat.size (BStd F + MStd F + LabStd F) + nOf F + 6) ^ 2
      ≤ ((12 * k₀ + 59) * P ^ 4) ^ 2 := Nat.pow_le_pow_left hin 2
    _ = (12 * k₀ + 59) ^ 2 * P ^ 8 := by ring

/-- `pitM` bedeli, yalnız sayılan `k ≤ k₀` varsayımıyla. -/
theorem pitM_std_bound' (k₀ : ℕ) (F : Formula ℚ) (hk' : kStd F ≤ k₀) :
    (pitM stdMC F).snd ≤ (12 * k₀ + 59) ^ 2 * T0 k₀ * (inSize F + 1) ^ (8 + (E0 k₀ + 5)) := by
  set P := inSize F + 1 with hP
  have hsP : fsize F + 1 ≤ P := by unfold inSize at hP; omega
  have hn := nOf_le F
  have hb := bStd_le' F k₀ hk'
  have hH : HStd F ≤ ((k₀ + 1) * P) ^ E0 k₀ := by
    unfold HStd
    refine le_trans (length_pts_le _ _ _) ?_
    refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul (show nOf F + 1 ≤ P by omega)
      (show kStd F + 1 ≤ k₀ + 1 by omega)) _) ?_
    rw [Nat.mul_comm P]
    exact Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hb
  have h1 := pitM_std_le F
  have h2 := totB_le k₀ (fsize F) (nOf F) (kStd F) (bStd F) (HStd F) P hsP hn hk' hb hH
  have h3 := cStd_le' F k₀ hk'
  calc (pitM stdMC F).snd ≤ cStd F * totB (fsize F) (nOf F) (kStd F) (bStd F) (HStd F) := h1
    _ ≤ ((12 * k₀ + 59) ^ 2 * P ^ 8) * (T0 k₀ * P ^ (E0 k₀ + 5)) := Nat.mul_le_mul h3 h2
    _ = (12 * k₀ + 59) ^ 2 * T0 k₀ * P ^ (8 + (E0 k₀ + 5)) := by ring

/-- Ön işlemenin (etiket, tekrar atma, indis, `k` sayımı) bedeli: read-k varsayımı yok. -/
theorem prefix_cost_le (F : Formula ℚ) :
    (labelsM stdMC F).snd + (uniqM stdMC [] (labels F)).snd +
      (relabelM stdMC (uniq [] (labels F)) F).snd + (kOfM stdMC (GOf F) (nOf F)).snd ≤
    cStd F * (4 * (fsize F + 1) ^ 2 + 4 * (fsize F + 1) ^ 2 + 4 * (fsize F + 1) ^ 2 +
      4 * (fsize F + 1) ^ 2) := by
  set s := fsize F with hs
  have hmc : stdMC.Bnd (BStd F) (MStd F) (LabStd F) (nOf F) (cStd F) :=
    stdMC_bnd (BStd F) (MStd F) (LabStd F) (nOf F)
  have hnl : nLeaves F ≤ s := nLeaves_le_fsize F
  have hn := nOf_le F
  have hLab : ∀ j ∈ F.leafVars, j ≤ LabStd F :=
    fun j hj => le_trans (le_maxLab hj) (Nat.le_add_right _ _)
  have hML : MStd F ≤ LabStd F := Nat.le_add_left _ _
  have hsM : s + 1 ≤ MStd F := by
    unfold MStd
    have : s + 1 ≤ (s + 1) ^ 2 := by nlinarith
    rw [← hs]
    omega
  have hLL : ∀ e ∈ uniq [] (labels F), e ≤ LabStd F := by
    intro e he
    rcases (mem_uniq [] _ e).mp he with h | h
    · simp at h
    · exact hLab e (mem_labels.mp h)
  have hGV := std_vars F
  have hGs : fsize (GOf F) = s := fsize_relabel _ F
  have hGl : nLeaves (GOf F) = nLeaves F := nLeaves_relabel _ F
  have a1 := labelsM_cost stdMC _ _ _ _ _ hmc s F hnl hLab
  have a2 := uniqM_cost stdMC _ _ _ _ _ hmc (nLeaves F) [] (labels F) (by simp)
    (fun j hj => hLab j (mem_labels.mp hj)) (by simp [length_labels])
  rw [length_labels] at a2
  have a3 := relabelM_cost stdMC _ _ _ _ _ hmc (uniq [] (labels F)) hLL
    (by unfold nOf at hn; omega) F hLab
  have a4 := kOfAux_cost stdMC _ _ _ _ _ hmc (GOf F)
    (fun j hj => by have := hGV j hj; unfold nOf at *; omega)
    (by rw [hGl]; omega) (by rw [hGl]; omega) (List.range (nOf F)) 0 (Nat.zero_le _)
    (fun i hi => by have := List.mem_range.mp hi; omega)
  rw [List.length_range, hGs] at a4
  rw [← hs] at a1 a3
  unfold kOfM
  set c := cStd F
  have e1 : s * ((s + 2) * c) ≤ c * (4 * (s + 1) ^ 2) := by
    have : s * (s + 2) ≤ 4 * (s + 1) ^ 2 := by nlinarith
    calc s * ((s + 2) * c) = (s * (s + 2)) * c := by ring
      _ ≤ (4 * (s + 1) ^ 2) * c := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have e2 : (nLeaves F * (3 * nLeaves F + 3) + 1) * c ≤ c * (4 * (s + 1) ^ 2) := by
    have : nLeaves F * (3 * nLeaves F + 3) + 1 ≤ 4 * (s + 1) ^ 2 := by nlinarith
    calc _ ≤ (4 * (s + 1) ^ 2) * c := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have e3 : s * ((2 * (uniq [] (labels F)).length + 2) * c) ≤ c * (4 * (s + 1) ^ 2) := by
    have h' : (uniq [] (labels F)).length ≤ s := by unfold nOf at hn; omega
    have : s * (2 * (uniq [] (labels F)).length + 2) ≤ 4 * (s + 1) ^ 2 := by nlinarith
    calc s * ((2 * (uniq [] (labels F)).length + 2) * c) =
          (s * (2 * (uniq [] (labels F)).length + 2)) * c := by ring
      _ ≤ (4 * (s + 1) ^ 2) * c := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have e4 : (nOf F * (2 * s + 2) + 1) * c ≤ c * (4 * (s + 1) ^ 2) := by
    have : nOf F * (2 * s + 2) + 1 ≤ 4 * (s + 1) ^ 2 := by nlinarith
    calc _ ≤ (4 * (s + 1) ^ 2) * c := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have e : c * (4 * (s + 1) ^ 2 + 4 * (s + 1) ^ 2 + 4 * (s + 1) ^ 2 + 4 * (s + 1) ^ 2) =
      c * (4 * (s + 1) ^ 2) + c * (4 * (s + 1) ^ 2) + c * (4 * (s + 1) ^ 2) +
        c * (4 * (s + 1) ^ 2) := by ring
  rw [e]
  omega

/-- **Bütün girdilerde polinom bedel (sabit `k₀`).** -/
theorem pitK_poly (k₀ : ℕ) : ∃ C e : ℕ, ∀ F : Formula ℚ,
    (pitK stdMC k₀ F).snd ≤ C * (inSize F + 1) ^ e := by
  refine ⟨(12 * k₀ + 59) ^ 2 * T0 k₀ + 71 ^ 2 * 16 + (Nat.size k₀ + 2),
    8 + (E0 k₀ + 5) + 10, fun F => ?_⟩
  set P := inSize F + 1 with hP
  have hP1 : 1 ≤ P := by omega
  have hsP : fsize F + 1 ≤ P := by unfold inSize at hP; omega
  set E := 8 + (E0 k₀ + 5) + 10 with hE
  have hkS : kStd F ≤ inSize F := by
    have := kOf_le_nLeaves (GOf F) (nOf F)
    rw [GOf, nLeaves_relabel] at this
    have := nLeaves_le_fsize F
    unfold kStd GOf at *
    unfold inSize
    omega
  -- ön işleme
  have hpre := prefix_cost_le F
  have hcS : cStd F ≤ (12 * inSize F + 59) ^ 2 * P ^ 8 := cStd_le' F (inSize F) hkS
  have hc71 : (12 * inSize F + 59) ^ 2 ≤ 71 ^ 2 * P ^ 2 := by
    have : 12 * inSize F + 59 ≤ 71 * P := by omega
    calc (12 * inSize F + 59) ^ 2 ≤ (71 * P) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 71 ^ 2 * P ^ 2 := by ring
  have hsq : (fsize F + 1) ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hsP 2
  have hpre' : (labelsM stdMC F).snd + (uniqM stdMC [] (labels F)).snd +
      (relabelM stdMC (uniq [] (labels F)) F).snd + (kOfM stdMC (GOf F) (nOf F)).snd ≤
      71 ^ 2 * 16 * P ^ E := by
    refine le_trans hpre ?_
    have h16 : 4 * (fsize F + 1) ^ 2 + 4 * (fsize F + 1) ^ 2 + 4 * (fsize F + 1) ^ 2 +
        4 * (fsize F + 1) ^ 2 ≤ 16 * P ^ 2 := by omega
    calc cStd F * (4 * (fsize F + 1) ^ 2 + 4 * (fsize F + 1) ^ 2 + 4 * (fsize F + 1) ^ 2 +
          4 * (fsize F + 1) ^ 2)
        ≤ (71 ^ 2 * P ^ 2 * P ^ 8) * (16 * P ^ 2) :=
          Nat.mul_le_mul (le_trans hcS (Nat.mul_le_mul_right _ hc71)) h16
      _ = 71 ^ 2 * 16 * P ^ 12 := by ring
      _ ≤ 71 ^ 2 * 16 * P ^ E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by omega))
  -- karşılaştırma
  have hcmp : stdMC.cmp (kStd F) k₀ ≤ (Nat.size k₀ + 2) * P ^ E := by
    have h1 : Nat.size (kStd F) ≤ P := le_trans (size_le_self _) (by omega)
    have h2 : 1 ≤ P ^ E := Nat.one_le_pow _ _ hP1
    have h3 : P ≤ P ^ E := by
      calc P = P ^ 1 := (pow_one P).symm
        _ ≤ P ^ E := Nat.pow_le_pow_right hP1 (by omega)
    simp only [stdMC]
    nlinarith
  unfold pitK
  dsimp only
  rw [pitK_kfst]
  simp only [labelsM_fst, uniqM_fst, relabelM_fst]
  have hG : relabel (fun j => (uniq [] (labels F)).idxOf j) F = GOf F := rfl
  have hnn : (uniq [] (labels F)).length = nOf F := rfl
  rw [hG, hnn]
  by_cases hk : kStd F ≤ k₀
  · simp only [hk, ↓reduceIte]
    have hm := pitM_std_bound' k₀ F hk
    have hm' : (pitM stdMC F).snd ≤ (12 * k₀ + 59) ^ 2 * T0 k₀ * P ^ E :=
      le_trans hm (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by omega)))
    have e : ((12 * k₀ + 59) ^ 2 * T0 k₀ + 71 ^ 2 * 16 + (Nat.size k₀ + 2)) * P ^ E =
        (12 * k₀ + 59) ^ 2 * T0 k₀ * P ^ E + 71 ^ 2 * 16 * P ^ E +
          (Nat.size k₀ + 2) * P ^ E := by ring
    rw [e]
    omega
  · simp only [hk, ↓reduceIte]
    have e : ((12 * k₀ + 59) ^ 2 * T0 k₀ + 71 ^ 2 * 16 + (Nat.size k₀ + 2)) * P ^ E =
        (12 * k₀ + 59) ^ 2 * T0 k₀ * P ^ E + 71 ^ 2 * 16 * P ^ E +
          (Nat.size k₀ + 2) * P ^ E := by ring
    rw [e]
    have : 0 ≤ (12 * k₀ + 59) ^ 2 * T0 k₀ * P ^ E := Nat.zero_le _
    omega

/-- **Read-5 dili için karar prosedürü.** -/
theorem pitK_read5 :
    (∀ F : Formula ℚ, (pitK stdMC 5 F).fst = true ↔ F.ReadK 5 ∧ F.toPoly = 0) ∧
    ∃ C e : ℕ, ∀ F : Formula ℚ, (pitK stdMC 5 F).snd ≤ C * (inSize F + 1) ^ e :=
  ⟨fun F => pitK_correct stdMC 5 F, pitK_poly 5⟩

end DeciderCost

end Formula

end NexusPit
