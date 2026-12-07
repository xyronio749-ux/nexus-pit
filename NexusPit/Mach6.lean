import NexusPit.Mach5

/-!
NEXUS-PIT — NX-094 (8): bütün çalıştırmanın bedeli.

* `pitM_cost_le`: işlem başı sınır `c` altında toplam `≤ c · totB s n k b H`.
* `stdMC_bnd`: standart log-maliyetli modelde işlem başı sınır
  `c = (4·size(B + M + Lab) + n + 6)²`.
* `pitM_arith_le`: yalnız kesir işlemlerini sayan modelde (`arithMC`) toplam
  `≤ totB s n k b H = O(s²H + s⁵)` (sabit `k` için).
-/

namespace NexusPit

namespace Formula

section RunCost

theorem Wt_relabel (ρ : ℕ → ℕ) : ∀ F : Formula ℚ, Wt (F.relabel ρ) = Wt F
  | leaf _ _ _ => rfl
  | const _ => rfl
  | add _ _ L R => by simp [relabel, Wt, Wt_relabel ρ L, Wt_relabel ρ R]
  | mul _ _ L R => by simp [relabel, Wt, Wt_relabel ρ L, Wt_relabel ρ R]

theorem nLeaves_relabel {K : Type*} (ρ : ℕ → ℕ) (F : Formula K) :
    nLeaves (F.relabel ρ) = nLeaves F := by
  simp [nLeaves, leafList_relabel]

theorem neffM_fst (mc : MCost) (k n : ℕ) : (neffM mc k n).fst = neff k n := rfl
theorem replicateM_fst (mc : MCost) (n : ℕ) : (replicateM mc n).fst = List.replicate n 0 := rfl

theorem length_uniq_labels (F : Formula ℚ) : (uniq [] (labels F)).length ≤ nLeaves F := by
  have := length_uniq_le [] (labels F)
  rw [length_labels] at this
  simpa using this

/-- Toplam bedel çarpanı. -/
def totB (s n k b H : ℕ) : ℕ :=
  s * (s + 2) + (s * (3 * s + 3) + 1) + s * (2 * n + 2) + (n * (2 * s + 2) + 1) +
    ((k + 6) * (n + 1) * 2 + 1) + 5 * (n + 1) * (k + 1) * ((n + 1) * (k + 1) + 1) ^ b +
    (2 * n + 1) + s * nodeB H s + 1

/-- **Bütün çalıştırmanın bedeli (genel model).** `L` tekrarsız etiketler, `n = |L|`,
`G` ardışık indisli formül, `k = kOf G n`, `b = N_eff − 1`. -/
theorem pitM_cost_le (mc : MCost) (B M Lab c : ℕ) (F : Formula ℚ)
    (hmc : mc.Bnd B M Lab (uniq [] (labels F)).length c)
    (hLab : ∀ j ∈ F.leafVars, j ≤ Lab) (hML : M ≤ Lab)
    (hM1 : fsize F * fsize F * fsize F *
      kOf (F.relabel (fun j => (uniq [] (labels F)).idxOf j)) (uniq [] (labels F)).length +
      fsize F * fsize F ≤ M)
    (hM2 : ((uniq [] (labels F)).length + 1) * ((uniq [] (labels F)).length + 1) ≤ M)
    (hkM : kOf (F.relabel (fun j => (uniq [] (labels F)).idxOf j)) (uniq [] (labels F)).length ≤ M)
    (hsM : fsize F ≤ M)
    (hB : Wt F * (M + 1) ^ nLeaves F ≤ B) :
    (pitM mc F).snd ≤ c * totB (fsize F) (uniq [] (labels F)).length
      (kOf (F.relabel (fun j => (uniq [] (labels F)).idxOf j)) (uniq [] (labels F)).length)
      (neff (kOf (F.relabel (fun j => (uniq [] (labels F)).idxOf j))
        (uniq [] (labels F)).length) (uniq [] (labels F)).length - 1)
      (pts (kOf (F.relabel (fun j => (uniq [] (labels F)).idxOf j)) (uniq [] (labels F)).length)
        (uniq [] (labels F)).length
        (neff (kOf (F.relabel (fun j => (uniq [] (labels F)).idxOf j))
          (uniq [] (labels F)).length) (uniq [] (labels F)).length - 1)).length := by
  set L := uniq [] (labels F) with hL
  set n := L.length with hn
  set G := F.relabel (fun j => L.idxOf j) with hG
  set k := kOf G n with hk
  set b := neff k n - 1 with hb
  set s := fsize F with hs
  have hnl : nLeaves F ≤ s := nLeaves_le_fsize F
  have hns : n ≤ s := le_trans (length_uniq_labels F) hnl
  have hLL : ∀ e ∈ L, e ≤ Lab := by
    intro e he
    rcases (mem_uniq [] _ e).mp he with h | h
    · simp at h
    · exact hLab e (mem_labels.mp h)
  have hGV : ∀ j ∈ G.leafVars, j < n := std_vars F
  have hGLab : ∀ j ∈ G.leafVars, j ≤ Lab := fun j hj => by
    have := hGV j hj
    omega
  have hGs : fsize G = s := fsize_relabel _ F
  have hGl : nLeaves G = nLeaves F := nLeaves_relabel _ F
  have a1 := labelsM_cost mc B M Lab n c hmc s F hnl hLab
  have a2 : (uniqM mc [] (labels F)).snd ≤ (s * (3 * s + 3) + 1) * c := by
    have := uniqM_cost mc B M Lab n c hmc (nLeaves F) [] (labels F) (by simp)
      (fun j hj => hLab j (mem_labels.mp hj)) (by simp [length_labels])
    rw [length_labels] at this
    refine le_trans this (Nat.mul_le_mul_right _ ?_)
    have : nLeaves F * (3 * nLeaves F + 3) ≤ s * (3 * s + 3) :=
      Nat.mul_le_mul hnl (by omega)
    omega
  have a3 := relabelM_cost mc B M Lab n c hmc L hLL (by omega) F hLab
  have a4 : (kOfM mc G n).snd ≤ (n * (2 * s + 2) + 1) * c := by
    have := kOfAux_cost mc B M Lab n c hmc G hGLab (by omega) (by omega) (List.range n) 0
      (Nat.zero_le _) (fun i hi => by have := List.mem_range.mp hi; omega)
    rw [List.length_range, hGs] at this
    exact this
  have a5 := neffM_cost mc B M Lab n c hmc k (by nlinarith) (by omega) (by nlinarith)
  have a6 := ptsM_cost mc B M Lab n c hmc k hkM n b
  have a7 := replicateM_cost mc B M Lab n c hmc n
  have a8 := prepM_cost_le mc B M Lab n c hmc k b s G hns (by omega)
    (by rw [Wt_relabel, hGl]; exact le_trans (Nat.mul_le_mul_left _ le_rfl) hB) hGV
    (by nlinarith) G (List.replicate n 0) [] 0 (mem_subs_self G) (by simp) (by simp)
    (fun j => by
      simp only [pt, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> simp) (by simp)
    (by omega)
  rw [hGs] at a8
  have a9 := hmc.step
  have e : c * totB s n k b (pts k n b).length = s * ((s + 2) * c) + (s * (3 * s + 3) + 1) * c +
      s * ((2 * n + 2) * c) + (n * (2 * s + 2) + 1) * c + ((k + 6) * (n + 1) * 2 + 1) * c +
      5 * (n + 1) * (k + 1) * c * ((n + 1) * (k + 1) + 1) ^ b + (2 * n + 1) * c +
      s * (c * nodeB (pts k n b).length s) + c := by
    unfold totB
    ring
  rw [← hs] at a1 a3
  rw [← hn] at a3
  unfold pitM
  simp only [labelsM_fst, uniqM_fst, relabelM_fst, kOfM_fst, neffM_fst, ptsM_fst, replicateM_fst]
  simp only [← hL, ← hn, ← hG, ← hk, ← hb]
  rw [e]
  omega

end RunCost

section StdBound

theorem zsize_mul (x y : ℤ) : zsize (x * y) ≤ zsize x + zsize y := by
  unfold zsize
  rw [Int.natAbs_mul]
  exact size_mul_le _ _

theorem zsize_natCast (m : ℕ) : zsize (m : ℤ) = Nat.size m := by
  simp [zsize]

/-- **Standart modelin işlem başı sınırı.** -/
theorem stdMC_bnd (B M Lab n : ℕ) :
    stdMC.Bnd B M Lab n ((4 * Nat.size (B + M + Lab) + n + 6) ^ 2) := by
  set S := Nat.size (B + M + Lab) with hS
  have sB : ∀ x, x ≤ B → Nat.size x ≤ S := fun x hx => Nat.size_le_size (by omega)
  have sM : ∀ x, x ≤ M → Nat.size x ≤ S := fun x hx => Nat.size_le_size (by omega)
  have sL : ∀ x, x ≤ Lab → Nat.size x ≤ S := fun x hx => Nat.size_le_size (by omega)
  have hC : ∀ t, t ≤ 3 * (S + 1) * (S + 1) + 4 * S + 2 + n →
      t ≤ (4 * S + n + 6) ^ 2 := by
    intro t ht
    nlinarith
  have hnum : ∀ p : QP, p.W ≤ B → zsize p.num ≤ S := fun p hp => sB _ (by unfold QP.W at hp; omega)
  have hden : ∀ p : QP, p.W ≤ B → Nat.size p.den ≤ S :=
    fun p hp => sB _ (by unfold QP.W at hp; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hq
    have h1 := hnum p hp
    have h2 := hnum q hq
    have h3 := hden p hp
    have h4 := hden q hq
    have h5 := zsize_mul p.num q.den
    have h6 := zsize_mul q.num p.den
    rw [zsize_natCast] at h5 h6
    apply hC
    simp only [stdMC, cZmul, cZadd, zsize_natCast]
    nlinarith
  · intro p q hp hq
    have h1 := hnum p hp
    have h2 := hnum q hq
    have h3 := hden p hp
    have h4 := hden q hq
    apply hC
    simp only [stdMC, cZmul, zsize_natCast]
    nlinarith
  · intro p hp
    have := hnum p hp
    apply hC
    simp only [stdMC]
    omega
  · intro a ha
    have := sM a ha
    apply hC
    simp only [stdMC]
    omega
  · intro q hq
    have h1 : Nat.size q.num.natAbs ≤ S := sB _ (by unfold wt at hq; omega)
    have h2 : Nat.size q.den ≤ S := sB _ (by unfold wt at hq; omega)
    apply hC
    simp only [stdMC]
    omega
  · intro i hi v hv
    have := sM v hv
    apply hC
    simp only [stdMC]
    omega
  · intro a b ha hb
    have := sM a ha
    have := sM b hb
    apply hC
    simp only [stdMC]
    omega
  · intro a b ha hb
    have h1 := sM a ha
    have h2 := sM b hb
    apply hC
    simp only [stdMC]
    nlinarith
  · intro a b ha hb
    have := sL a ha
    have := sL b hb
    apply hC
    simp only [stdMC]
    omega
  · intro a ha
    have := sM a ha
    apply hC
    simp only [stdMC]
    omega
  · intro a ha
    have := sL a ha
    apply hC
    simp only [stdMC]
    omega
  · apply hC
    simp only [stdMC]
    omega

end StdBound

end Formula

end NexusPit
