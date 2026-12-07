import NexusPit.PIT2

/-!
NEXUS-PIT — madde 12 (3): deterministik white-box PIT algoritması ve doğruluğu.

Algoritma aşağıdan yukarı çalışır. Her alt formül için `(G', σ)` döndürür:
* `G'` aynı polinomu hesaplar, okuma sayısı artmaz; polinomu sıfırsa `G' = const 0`
  (sıfır alt formül temizliği, sabitler afin olarak ebeveyne katlanır, β korunur);
* `σ`'da `G'`'nün korunan bütün alt formülleri (kendisi dahil, sabit değilse) sıfırdan farklıdır.

Kapı adımı (`gateStep`):
1. Çocukların noktaları `σ_L + μ(σ_R − σ_L)` ile birleştirilir; `μ ∈ ℕ` bütün korunan alt
   formülleri sıfırdan farklı tutan ilk değer (`Nat.find`).
2. Katlanmış kapı `v`, vuruş listesindeki (`hitList`, desteği `< NK k`, değerleri `{0..k}`)
   bütün `σ + h` noktalarında sınanır. Hepsi sıfırsa `v ≡ 0` (`pit_criterion`).
3. Değilse ilk tanık `h` ve `σ + λh`'de `v` ile bütün alt formülleri sıfır olmayan ilk `λ ∈ ℕ`.

* `pitDecide F`: `k = maxReads F` ile algoritma; kanıt argümanı yok.
* `pitDecide_correct`: `pitDecide F = true ↔ F.toPoly = 0` (karakteristik 0 cisim).

Bu teorem DOĞRULUKTUR; çalışma süresi ve bit karmaşıklığı (madde 13) ayrı ve kanıtlanmadı.
-/

namespace NexusPit

namespace Formula

open MvPolynomial

section Algo

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- Algoritmanın değişmezi. -/
structure PrepInv (G : Formula K) (r : Formula K × (ℕ → K)) : Prop where
  poly : r.fst.toPoly = G.toPoly
  reads : ∀ i, r.fst.reads i ≤ G.reads i
  prot : ∀ H ∈ protect r.fst, evalF r.snd H ≠ 0
  zero : r.fst.toPoly = 0 → r.fst = const 0

omit [Field K] [DecidableEq K] [CharZero K] in
theorem mem_protect {G H : Formula K} (h : H ∈ protect G) : H = G ∨ H ∈ G.properSubs := by
  cases G with
  | const c => simp [protect] at h
  | leaf i a b => simpa [protect, subs, properSubs] using h
  | add α β L R => simpa [protect, subs, properSubs] using h
  | mul α β L R => simpa [protect, subs, properSubs] using h

/-- **Kapı adımı.** -/
def gateStep (k : ℕ) (v : Formula K) (hk : v.ReadK k) (σL σR : ℕ → K)
    (PL PR : List (Formula K)) (hL : ∀ H ∈ PL, evalF σL H ≠ 0)
    (hR : ∀ H ∈ PR, evalF σR H ≠ 0) (hv : ∀ H ∈ v.properSubs, H ∈ PL ++ PR) :
    {r : Formula K × (ℕ → K) // r.fst.toPoly = v.toPoly ∧ (∀ i, r.fst.reads i ≤ v.reads i) ∧
      (∀ H ∈ protect r.fst, evalF r.snd H ≠ 0) ∧ (r.fst.toPoly = 0 → r.fst = const 0)} :=
  have hmerge : ∃ n : ℕ, ∀ H ∈ PL ++ PR,
      evalF (fun j => σL j + (n : K) * (σR j - σL j)) H ≠ 0 :=
    exists_good_param σL (fun j => σR j - σL j) (PL ++ PR) (by
      intro H hH
      rcases List.mem_append.mp hH with h | h
      · exact ⟨0, by simpa using hL H h⟩
      · exact ⟨1, by simpa using hR H h⟩)
  let σm : ℕ → K := fun j => σL j + ((Nat.find hmerge : ℕ) : K) * (σR j - σL j)
  have hm : ∀ H ∈ PL ++ PR, evalF σm H ≠ 0 := Nat.find_spec hmerge
  have hsub : ∀ H ∈ v.properSubs, evalF σm H ≠ 0 := fun H hH => hm H (hv H hH)
  if htest : ∀ h ∈ hitList k (NK k) (v.leafVars.sort (· ≤ ·)),
      evalF (fun j => h j + σm j) v = 0 then
    have hz : v.toPoly = 0 := by
      apply (pit_criterion v k hk σm (fun G hG => by rw [← evalF_eq]; exact hsub G hG)).mpr
      intro x hx ⟨T, hT, hTV, hx0⟩
      rw [← evalF_eq]
      apply htest x
      apply mem_hitList_of_grid k (NK k) _ (Finset.sort_nodup _ _) x hx T hT
      · intro i hi
        rw [Finset.mem_sort]
        exact hTV hi
      · exact hx0
    ⟨(const 0, σm), by
      refine ⟨by simp [toPoly, hz], fun i => by simp [reads], by simp [protect],
        fun _ => rfl⟩⟩
  else
    match hf : (hitList k (NK k) (v.leafVars.sort (· ≤ ·))).find?
        (fun h => decide (evalF (fun j => h j + σm j) v ≠ 0)) with
    | none => absurd (by
        intro h hh
        have := List.find?_eq_none.mp hf h hh
        simpa using this) htest
    | some h =>
      have hh : evalF (fun j => h j + σm j) v ≠ 0 := by
        have := List.find?_some hf
        simpa using this
      have hex : ∃ n : ℕ, ∀ H ∈ protect v,
          evalF (fun j => σm j + (n : K) * h j) H ≠ 0 :=
        exists_good_param σm h (protect v) (by
          intro H hH
          rcases mem_protect hH with rfl | hH'
          · refine ⟨1, ?_⟩
            have e : (fun j => σm j + (1 : K) * h j) = fun j => h j + σm j := by
              funext j
              ring
            rw [e]
            exact hh
          · exact ⟨0, by simpa using hsub H hH'⟩)
      ⟨(v, fun j => σm j + ((Nat.find hex : ℕ) : K) * h j), by
        refine ⟨rfl, fun i => le_rfl, Nat.find_spec hex, fun hz => ?_⟩
        exfalso
        apply hh
        rw [evalF_eq, hz, map_zero]⟩

omit [Field K] [DecidableEq K] [CharZero K] in
theorem readK_add_left {k : ℕ} {α β : K} {L R : Formula K} (h : (add α β L R).ReadK k) :
    L.ReadK k := fun i => le_trans (Nat.le_add_right _ _) (h i)

omit [Field K] [DecidableEq K] [CharZero K] in
theorem readK_add_right {k : ℕ} {α β : K} {L R : Formula K} (h : (add α β L R).ReadK k) :
    R.ReadK k := fun i => le_trans (Nat.le_add_left _ _) (h i)

omit [Field K] [DecidableEq K] [CharZero K] in
theorem readK_mul_left {k : ℕ} {α β : K} {L R : Formula K} (h : (mul α β L R).ReadK k) :
    L.ReadK k := fun i => le_trans (Nat.le_add_right _ _) (h i)

omit [Field K] [DecidableEq K] [CharZero K] in
theorem readK_mul_right {k : ℕ} {α β : K} {L R : Formula K} (h : (mul α β L R).ReadK k) :
    R.ReadK k := fun i => le_trans (Nat.le_add_left _ _) (h i)

/-- **Aşağıdan yukarı hazırlık.** -/
def prep (k : ℕ) : (G : Formula K) → G.ReadK k → {r : Formula K × (ℕ → K) // PrepInv G r}
  | leaf i a b, _ =>
      if ha : a = 0 then
        ⟨(const b, fun _ => 0), by
          refine ⟨by simp [toPoly, ha], fun j => by simp [reads], by simp [protect], ?_⟩
          intro hz
          simp only [toPoly, C_eq_zero] at hz
          simp [hz]⟩
      else
        ⟨(leaf i a b, fun j => if j = i ∧ b = 0 then 1 else 0), by
          have hval : evalF (fun j => if j = i ∧ b = 0 then (1 : K) else 0) (leaf i a b) ≠ 0 := by
            by_cases hb : b = 0
            · simp [evalF, hb, ha]
            · simp [evalF, hb]
          refine ⟨rfl, fun j => le_rfl, ?_, ?_⟩
          · intro H hH
            simp only [protect, subs, List.mem_singleton] at hH
            rw [hH]
            exact hval
          · intro hz
            exfalso
            apply hval
            rw [evalF_eq, hz, map_zero]⟩
  | const c, _ =>
      ⟨(const c, fun _ => 0), by
        refine ⟨rfl, fun j => le_rfl, by simp [protect], ?_⟩
        intro hz
        simp only [toPoly, C_eq_zero] at hz
        simp [hz]⟩
  | add α β L R, hk =>
      let rL := prep k L (readK_add_left hk)
      let rR := prep k R (readK_add_right hk)
      let v := combineAdd α β rL.val.fst rR.val.fst
      have hkv : v.ReadK k := fun i => le_trans (reads_combineAdd α β _ _ i)
        (le_trans (Nat.add_le_add (rL.property.reads i) (rR.property.reads i)) (hk i))
      let s := gateStep k v hkv rL.val.snd rR.val.snd (protect rL.val.fst) (protect rR.val.fst)
        rL.property.prot rR.property.prot (properSubs_combineAdd α β _ _)
      ⟨s.val, by
        obtain ⟨s1, s2, s3, s4⟩ := s.property
        refine ⟨?_, ?_, s3, s4⟩
        · rw [s1, toPoly_combineAdd, rL.property.poly, rR.property.poly]
          rfl
        · intro i
          exact le_trans (s2 i) (le_trans (reads_combineAdd α β _ _ i)
            (Nat.add_le_add (rL.property.reads i) (rR.property.reads i)))⟩
  | mul α β L R, hk =>
      let rL := prep k L (readK_mul_left hk)
      let rR := prep k R (readK_mul_right hk)
      let v := combineMul α β rL.val.fst rR.val.fst
      have hkv : v.ReadK k := fun i => le_trans (reads_combineMul α β _ _ i)
        (le_trans (Nat.add_le_add (rL.property.reads i) (rR.property.reads i)) (hk i))
      let s := gateStep k v hkv rL.val.snd rR.val.snd (protect rL.val.fst) (protect rR.val.fst)
        rL.property.prot rR.property.prot (properSubs_combineMul α β _ _)
      ⟨s.val, by
        obtain ⟨s1, s2, s3, s4⟩ := s.property
        refine ⟨?_, ?_, s3, s4⟩
        · rw [s1, toPoly_combineMul, rL.property.poly, rR.property.poly]
          rfl
        · intro i
          exact le_trans (s2 i) (le_trans (reads_combineMul α β _ _ i)
            (Nat.add_le_add (rL.property.reads i) (rR.property.reads i)))⟩

/-- Formülün en büyük okuma sayısı. -/
def maxReads (F : Formula K) : ℕ := F.leafVars.sup F.reads

omit [Field K] [DecidableEq K] [CharZero K] in
theorem readK_maxReads (F : Formula K) : F.ReadK (maxReads F) := by
  classical
  intro i
  by_cases hi : i ∈ F.leafVars
  · exact Finset.le_sup (f := F.reads) hi
  · have : F.reads i = 0 := by
      rw [reads_eq_countP, List.countP_eq_zero]
      intro u hu hui
      apply hi
      simp only [leafVars, List.mem_toFinset, List.mem_map]
      exact ⟨u, hu, by simpa using hui⟩
    rw [this]
    exact Nat.zero_le _

/-- **Deterministik white-box PIT.** `true` ⇔ polinom sıfır. -/
def pitDecide (F : Formula K) : Bool :=
  match (prep (maxReads F) F (readK_maxReads F)).val.fst with
  | const c => decide (c = 0)
  | _ => false

/-- **Algoritmanın doğruluğu (madde 12).** -/
theorem pitDecide_correct (F : Formula K) : pitDecide F = true ↔ F.toPoly = 0 := by
  unfold pitDecide
  generalize prep (maxReads F) F (readK_maxReads F) = r
  obtain ⟨⟨G, σ⟩, hI⟩ := r
  have hpoly := hI.poly
  have hzero := hI.zero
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

end Algo

end Formula

end NexusPit
