import NexusPit.Cmplx2

/-!
NEXUS-PIT — madde 13 (3): sayaçlı algoritma ve işlem sayısı.

**Maliyet modeli.** `CostModel K` her temel işlemin bedelini verir: `ℕ → K` dönüşümü (`cast`),
cisim toplaması (`add`), çarpması (`mul`), sıfır sınaması (`test`) ve nokta koordinatı başına
doğal sayı aritmetiği (`nat`). `pitRun cm F` algoritmanın kendisidir ve `(sonuç, bedel)` döner;
`pitRun_fst`: sonucu `pitDecide2 F`'dir (her `cm` için). Böylece maliyet teoremi uygulanan
algoritmanın sayacına aittir.

Modelde sayılmayanlar (açıkça): liste kurma/gezme, kapanış (closure) değerlendirmesi, `varList`,
`maxReads`, `scanBound` hesapları. Bunların boyutu aşağıdaki sınırlarla polinomdur ama ayrı bir
RAM modeli teoremi YAZILMADI.

* `prep2_fst_eq_proc`: işlenmiş formül `σ`'dan bağımsızdır (`proc G`).
* `gate2C_cost`, `prep2C_cost`: genel maliyet teoremi (işlem başı bedel `≤ c` varsayımıyla).
* `prep2_coord_le`: son nokta koordinatları `≤ k·s³`; her kapıda `t ≤ s²` (`gate2_t_le`).
* `pitRun_unit_le`: birim modelde toplam işlem sayısı sabit `k` için `s`'de polinom.
-/

namespace NexusPit

namespace Formula

open MvPolynomial

section Size

variable {K : Type*}

/-- Düğüm sayısı (değişken yaprakları dahil). -/
def fsize : Formula K → ℕ
  | leaf _ _ _ => 1
  | const _ => 1
  | add _ _ L R => fsize L + fsize R + 1
  | mul _ _ L R => fsize L + fsize R + 1

theorem one_le_fsize : ∀ G : Formula K, 1 ≤ fsize G
  | leaf _ _ _ => le_rfl
  | const _ => le_rfl
  | add _ _ _ _ => by simp [fsize]
  | mul _ _ _ _ => by simp [fsize]

theorem length_subs : ∀ G : Formula K, G.subs.length = fsize G
  | leaf _ _ _ => rfl
  | const _ => rfl
  | add _ _ L R => by simp [subs, fsize, length_subs L, length_subs R]
  | mul _ _ L R => by simp [subs, fsize, length_subs L, length_subs R]

theorem fsize_le_of_mem_subs : ∀ {G H : Formula K}, H ∈ G.subs → fsize H ≤ fsize G
  | leaf _ _ _, H, h => by simp only [subs, List.mem_singleton] at h; subst h; exact le_rfl
  | const _, H, h => by simp only [subs, List.mem_singleton] at h; subst h; exact le_rfl
  | add _ _ L R, H, h => by
      simp only [subs, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact le_rfl
      · have := fsize_le_of_mem_subs h; simp only [fsize]; omega
      · have := fsize_le_of_mem_subs h; simp only [fsize]; omega
  | mul _ _ L R, H, h => by
      simp only [subs, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact le_rfl
      · have := fsize_le_of_mem_subs h; simp only [fsize]; omega
      · have := fsize_le_of_mem_subs h; simp only [fsize]; omega

theorem subs_trans : ∀ {G H J : Formula K}, H ∈ G.subs → J ∈ H.subs → J ∈ G.subs
  | leaf _ _ _, H, J, h, hJ => by simp only [subs, List.mem_singleton] at h; subst h; exact hJ
  | const _, H, J, h, hJ => by simp only [subs, List.mem_singleton] at h; subst h; exact hJ
  | add _ _ L R, H, J, h, hJ => by
      simp only [subs, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · simpa [subs] using hJ
      · exact Or.inr (Or.inl (subs_trans h hJ))
      · exact Or.inr (Or.inr (subs_trans h hJ))
  | mul _ _ L R, H, J, h, hJ => by
      simp only [subs, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · simpa [subs] using hJ
      · exact Or.inr (Or.inl (subs_trans h hJ))
      · exact Or.inr (Or.inr (subs_trans h hJ))

theorem nLeaves_le_fsize : ∀ G : Formula K, nLeaves G ≤ fsize G
  | leaf _ _ _ => by simp [nLeaves, leafList, fsize]
  | const _ => by simp [nLeaves, leafList, fsize]
  | add α β L R => by
      rw [nLeaves_add]
      have := nLeaves_le_fsize L
      have := nLeaves_le_fsize R
      simp only [fsize]
      omega
  | mul α β L R => by
      rw [nLeaves_mul]
      have := nLeaves_le_fsize L
      have := nLeaves_le_fsize R
      simp only [fsize]
      omega

theorem length_protect_le (G : Formula K) : (protect G).length ≤ fsize G := by
  cases G <;> simp [protect, length_subs, fsize]

theorem mem_subs_of_mem_protect {G H : Formula K} (h : H ∈ protect G) : H ∈ G.subs := by
  cases G <;> simp_all [protect]

theorem card_leafVars_le (F : Formula K) : F.leafVars.card ≤ fsize F := by
  classical
  refine le_trans ?_ (nLeaves_le_fsize F)
  unfold leafVars nLeaves
  refine le_trans (List.toFinset_card_le _) ?_
  simp

theorem fsize_affineApply [Field K] (a b : K) (G : Formula K) :
    fsize (affineApply a b G) = fsize G := by
  cases G <;> rfl

theorem fsize_combineAdd [Field K] (α β : K) (L R : Formula K) :
    fsize (combineAdd α β L R) ≤ fsize L + fsize R + 1 := by
  cases L <;> cases R <;> simp [combineAdd, fsize, fsize_affineApply] <;> omega

theorem fsize_combineMul [Field K] (α β : K) (L R : Formula K) :
    fsize (combineMul α β L R) ≤ fsize L + fsize R + 1 := by
  cases L <;> cases R <;> simp [combineMul, fsize, fsize_affineApply] <;> omega

end Size

section Proc

variable {K : Type*} [Field K] [DecidableEq K]

open Classical in
/-- İşlenmiş formül (σ'dan bağımsız tanım). -/
noncomputable def proc : Formula K → Formula K
  | const c => const c
  | leaf i a b => if (leaf i a b : Formula K).toPoly = 0 then const 0 else leaf i a b
  | add α β L R =>
      if (add α β L R).toPoly = 0 then const 0 else combineAdd α β (proc L) (proc R)
  | mul α β L R =>
      if (mul α β L R).toPoly = 0 then const 0 else combineMul α β (proc L) (proc R)

/-- Kapıda sınanan katlanmış düğüm. -/
noncomputable def procIn : Formula K → Formula K
  | const c => const c
  | leaf i a b => leaf i a b
  | add α β L R => combineAdd α β (proc L) (proc R)
  | mul α β L R => combineMul α β (proc L) (proc R)

theorem fsize_proc : ∀ G : Formula K, fsize (proc G) ≤ fsize G
  | const _ => le_rfl
  | leaf i a b => by unfold proc; split_ifs <;> simp [fsize]
  | add α β L R => by
      unfold proc
      split_ifs
      · simp [fsize]
      · have := fsize_combineAdd α β (proc L) (proc R)
        have := fsize_proc L
        have := fsize_proc R
        simp only [fsize]
        omega
  | mul α β L R => by
      unfold proc
      split_ifs
      · simp [fsize]
      · have := fsize_combineMul α β (proc L) (proc R)
        have := fsize_proc L
        have := fsize_proc R
        simp only [fsize]
        omega

theorem fsize_procIn (G : Formula K) : fsize (procIn G) ≤ fsize G := by
  cases G with
  | const _ => exact le_rfl
  | leaf _ _ _ => exact le_rfl
  | add α β L R =>
      have := fsize_combineAdd α β (proc L) (proc R)
      have := fsize_proc L
      have := fsize_proc R
      simp only [procIn, fsize] at *
      omega
  | mul α β L R =>
      have := fsize_combineMul α β (proc L) (proc R)
      have := fsize_proc L
      have := fsize_proc R
      simp only [procIn, fsize] at *
      omega

theorem gate2_fst_eq [CharZero K] {k N : ℕ} {V : List ℕ} {v : Formula K} {σ : ℕ → ℕ}
    {Ps : List (Formula K)}
    (hg : ((gate2 k N V v σ Ps).fst = const 0 ∧ v.toPoly = 0 ∧ (gate2 k N V v σ Ps).snd = σ) ∨
      ((gate2 k N V v σ Ps).fst = v ∧ v.toPoly ≠ 0 ∧
        ∀ H ∈ Ps ++ [v], evalAt (gate2 k N V v σ Ps).snd H ≠ 0)) :
    (gate2 k N V v σ Ps).fst = if v.toPoly = 0 then const 0 else v := by
  rcases hg with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · simp only [h1, h2, ↓reduceIte]
  · simp only [h1, h2, ↓reduceIte]

/-- **İşlenmiş formül σ'dan bağımsızdır.** Kapıda sınanan düğüm `procIn G`'dir. -/
theorem prep2_fst_eq_proc [CharZero K] (k N : ℕ) (V : List ℕ) (hVn : V.Nodup)
    (hN : ∀ j ≤ V.length, j < NK k → j < N) :
    ∀ (G : Formula K) (σ : ℕ → ℕ) (Ps : List (Formula K)), G.ReadK k →
      (∀ j ∈ G.leafVars, j ∈ V) → (∀ H ∈ Ps, evalAt σ H ≠ 0) →
      (prep2 k N V G σ Ps).fst = proc G
  | const c, σ, Ps, _, _, _ => rfl
  | leaf i a b, σ, Ps, hk, hV, hP => by
      simp only [prep2, proc]
      rw [gate2_fst_eq (gate2_spec k N V _ σ Ps hk hV hVn hN hP (by simp [properSubs]))]
  | add α β L R, σ, Ps, hk, hV, hP => by
      have hVL : ∀ j ∈ L.leafVars, j ∈ V := fun j hj => hV j (mem_leafVars_add.mpr (Or.inl hj))
      have hVR : ∀ j ∈ R.leafVars, j ∈ V := fun j hj => hV j (mem_leafVars_add.mpr (Or.inr hj))
      have IL := prep2_spec k N V hVn hN L σ Ps (readK_add_left hk) hVL hP
      have EL := prep2_fst_eq_proc k N V hVn hN L σ Ps (readK_add_left hk) hVL hP
      have IR := prep2_spec k N V hVn hN R (prep2 k N V L σ Ps).snd
        (Ps ++ protect (prep2 k N V L σ Ps).fst) (readK_add_right hk) hVR IL.prot
      have ER := prep2_fst_eq_proc k N V hVn hN R (prep2 k N V L σ Ps).snd
        (Ps ++ protect (prep2 k N V L σ Ps).fst) (readK_add_right hk) hVR IL.prot
      have hspec := (prep2_spec k N V hVn hN (add α β L R) σ Ps hk hV hP)
      simp only [prep2] at hspec ⊢
      generalize prep2 k N V L σ Ps = rL at IL IR EL ER hspec ⊢
      generalize prep2 k N V R rL.snd (Ps ++ protect rL.fst) = rR at IR ER hspec ⊢
      have hreads : ∀ i, (combineAdd α β rL.fst rR.fst).reads i ≤ (add α β L R).reads i :=
        fun i => le_trans (reads_combineAdd α β _ _ i)
          (Nat.add_le_add (IL.reads i) (IR.reads i))
      have hsub : ∀ H ∈ (combineAdd α β rL.fst rR.fst).properSubs,
          H ∈ Ps ++ protect rL.fst ++ protect rR.fst := by
        intro H hH
        rcases List.mem_append.mp (properSubs_combineAdd α β _ _ H hH) with h | h
        · exact List.mem_append_left _ (List.mem_append_right _ h)
        · exact List.mem_append_right _ h
      have hvars : ∀ j ∈ (combineAdd α β rL.fst rR.fst).leafVars, j ∈ V := by
        intro j hj
        rcases mem_leafVars_combineAdd hj with h | h
        · exact hVL j (IL.vars j h)
        · exact hVR j (IR.vars j h)
      rw [gate2_fst_eq (gate2_spec k N V _ _ _ (fun i => le_trans (hreads i) (hk i)) hvars hVn hN
        IR.prot hsub), toPoly_combineAdd, IL.poly, IR.poly, EL, ER]
      simp only [proc, toPoly]
      congr
  | mul α β L R, σ, Ps, hk, hV, hP => by
      have hVL : ∀ j ∈ L.leafVars, j ∈ V := fun j hj => hV j (mem_leafVars_mul.mpr (Or.inl hj))
      have hVR : ∀ j ∈ R.leafVars, j ∈ V := fun j hj => hV j (mem_leafVars_mul.mpr (Or.inr hj))
      have IL := prep2_spec k N V hVn hN L σ Ps (readK_mul_left hk) hVL hP
      have EL := prep2_fst_eq_proc k N V hVn hN L σ Ps (readK_mul_left hk) hVL hP
      have IR := prep2_spec k N V hVn hN R (prep2 k N V L σ Ps).snd
        (Ps ++ protect (prep2 k N V L σ Ps).fst) (readK_mul_right hk) hVR IL.prot
      have ER := prep2_fst_eq_proc k N V hVn hN R (prep2 k N V L σ Ps).snd
        (Ps ++ protect (prep2 k N V L σ Ps).fst) (readK_mul_right hk) hVR IL.prot
      have hspec := (prep2_spec k N V hVn hN (mul α β L R) σ Ps hk hV hP)
      simp only [prep2] at hspec ⊢
      generalize prep2 k N V L σ Ps = rL at IL IR EL ER hspec ⊢
      generalize prep2 k N V R rL.snd (Ps ++ protect rL.fst) = rR at IR ER hspec ⊢
      have hreads : ∀ i, (combineMul α β rL.fst rR.fst).reads i ≤ (mul α β L R).reads i :=
        fun i => le_trans (reads_combineMul α β _ _ i)
          (Nat.add_le_add (IL.reads i) (IR.reads i))
      have hsub : ∀ H ∈ (combineMul α β rL.fst rR.fst).properSubs,
          H ∈ Ps ++ protect rL.fst ++ protect rR.fst := by
        intro H hH
        rcases List.mem_append.mp (properSubs_combineMul α β _ _ H hH) with h | h
        · exact List.mem_append_left _ (List.mem_append_right _ h)
        · exact List.mem_append_right _ h
      have hvars : ∀ j ∈ (combineMul α β rL.fst rR.fst).leafVars, j ∈ V := by
        intro j hj
        rcases mem_leafVars_combineMul hj with h | h
        · exact hVL j (IL.vars j h)
        · exact hVR j (IR.vars j h)
      rw [gate2_fst_eq (gate2_spec k N V _ _ _ (fun i => le_trans (hreads i) (hk i)) hvars hVn hN
        IR.prot hsub), toPoly_combineMul, IL.poly, IR.poly, EL, ER]
      simp only [proc, toPoly]
      congr

end Proc

section CostModelDef

/-- **Maliyet modeli.** Her temel işlemin bedeli. -/
structure CostModel (K : Type*) where
  /-- Nokta koordinatını okuyup `K`'ya çevirme. -/
  cast : ℕ → ℕ
  /-- Cisim toplaması. -/
  add : K → K → ℕ
  /-- Cisim çarpması. -/
  mul : K → K → ℕ
  /-- Sıfır sınaması. -/
  test : K → ℕ
  /-- Sonucu verilen değer olan doğal sayı işlemi (koordinat aritmetiği). -/
  nat : ℕ → ℕ

/-- Birim maliyet: her işlem 1 (soyut cisim işlemi modeli). -/
def unitCM (K : Type*) : CostModel K :=
  ⟨fun _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ => 1, fun _ => 1⟩

@[simp] theorem unitCM_cast {K : Type*} (n : ℕ) : (unitCM K).cast n = 1 := rfl
@[simp] theorem unitCM_add {K : Type*} (a b : K) : (unitCM K).add a b = 1 := rfl
@[simp] theorem unitCM_mul {K : Type*} (a b : K) : (unitCM K).mul a b = 1 := rfl
@[simp] theorem unitCM_test {K : Type*} (a : K) : (unitCM K).test a = 1 := rfl
@[simp] theorem unitCM_nat {K : Type*} (n : ℕ) : (unitCM K).nat n = 1 := rfl

end CostModelDef

section Instr

variable {K : Type*} [Field K]

/-- Sayaçlı değerlendirme. -/
def evalC (cm : CostModel K) (x : ℕ → ℕ) : Formula K → K × ℕ
  | leaf i a b =>
      (a * (x i : K) + b, cm.cast (x i) + cm.mul a (x i : K) + cm.add (a * (x i : K)) b)
  | const c => (c, 0)
  | add α β L R =>
      let l := evalC cm x L
      let r := evalC cm x R
      (α * (l.fst + r.fst) + β,
        l.snd + r.snd + cm.add l.fst r.fst + cm.mul α (l.fst + r.fst) +
          cm.add (α * (l.fst + r.fst)) β)
  | mul α β L R =>
      let l := evalC cm x L
      let r := evalC cm x R
      (α * (l.fst * r.fst) + β,
        l.snd + r.snd + cm.mul l.fst r.fst + cm.mul α (l.fst * r.fst) +
          cm.add (α * (l.fst * r.fst)) β)

theorem evalC_fst (cm : CostModel K) (x : ℕ → ℕ) : ∀ G : Formula K,
    (evalC cm x G).fst = evalAt x G
  | leaf i a b => rfl
  | const c => rfl
  | add α β L R => by
      simp only [evalC, evalC_fst cm x L, evalC_fst cm x R]
      rfl
  | mul α β L R => by
      simp only [evalC, evalC_fst cm x L, evalC_fst cm x R]
      rfl

theorem evalC_unit_le (x : ℕ → ℕ) : ∀ G : Formula K, (evalC (unitCM K) x G).snd ≤ 3 * fsize G
  | leaf i a b => by simp [evalC, unitCM, fsize]
  | const c => by simp [evalC]
  | add α β L R => by
      have := evalC_unit_le x L
      have := evalC_unit_le x R
      simp only [evalC, fsize, unitCM_add, unitCM_mul]
      omega
  | mul α β L R => by
      have := evalC_unit_le x L
      have := evalC_unit_le x R
      simp only [evalC, fsize, unitCM_add, unitCM_mul]
      omega

/-- Afin katlama, sayaçlı. -/
def affineApplyC (cm : CostModel K) (a b : K) : Formula K → Formula K × ℕ
  | leaf i a' b' => (leaf i (a * a') (a * b' + b), cm.mul a a' + cm.mul a b' + cm.add (a * b') b)
  | const c => (const (a * c + b), cm.mul a c + cm.add (a * c) b)
  | add α β L R => (add (a * α) (a * β + b) L R, cm.mul a α + cm.mul a β + cm.add (a * β) b)
  | mul α β L R => (mul (a * α) (a * β + b) L R, cm.mul a α + cm.mul a β + cm.add (a * β) b)

theorem affineApplyC_fst (cm : CostModel K) (a b : K) (G : Formula K) :
    (affineApplyC cm a b G).fst = affineApply a b G := by
  cases G <;> rfl

/-- Toplama kapısı katlaması, sayaçlı. -/
def combineAddC (cm : CostModel K) (α β : K) : Formula K → Formula K → Formula K × ℕ
  | const c, const d =>
      (const (α * (c + d) + β), cm.add c d + cm.mul α (c + d) + cm.add (α * (c + d)) β)
  | const c, R =>
      ((affineApplyC cm α (α * c + β) R).fst,
        cm.mul α c + cm.add (α * c) β + (affineApplyC cm α (α * c + β) R).snd)
  | L, const d =>
      ((affineApplyC cm α (α * d + β) L).fst,
        cm.mul α d + cm.add (α * d) β + (affineApplyC cm α (α * d + β) L).snd)
  | L, R => (add α β L R, 0)

/-- Çarpma kapısı katlaması, sayaçlı. -/
def combineMulC (cm : CostModel K) (α β : K) : Formula K → Formula K → Formula K × ℕ
  | const c, const d =>
      (const (α * (c * d) + β), cm.mul c d + cm.mul α (c * d) + cm.add (α * (c * d)) β)
  | const c, R => ((affineApplyC cm (α * c) β R).fst,
      cm.mul α c + (affineApplyC cm (α * c) β R).snd)
  | L, const d => ((affineApplyC cm (α * d) β L).fst,
      cm.mul α d + (affineApplyC cm (α * d) β L).snd)
  | L, R => (mul α β L R, 0)

theorem combineAddC_fst (cm : CostModel K) (α β : K) (L R : Formula K) :
    (combineAddC cm α β L R).fst = combineAdd α β L R := by
  cases L <;> cases R <;> rfl

theorem combineMulC_fst (cm : CostModel K) (α β : K) (L R : Formula K) :
    (combineMulC cm α β L R).fst = combineMul α β L R := by
  cases L <;> cases R <;> rfl

theorem combineAddC_unit_le (α β : K) (L R : Formula K) :
    (combineAddC (unitCM K) α β L R).snd ≤ 5 := by
  cases L <;> cases R <;> simp [combineAddC, affineApplyC, unitCM]

theorem combineMulC_unit_le (α β : K) (L R : Formula K) :
    (combineMulC (unitCM K) α β L R).snd ≤ 5 := by
  cases L <;> cases R <;> simp [combineMulC, affineApplyC, unitCM]

/-- Bir listenin ilk uygun elemanı, sınanan elemanların bedeliyle. -/
def findC {α : Type*} (p : α → Bool × ℕ) : List α → Option α × ℕ
  | [] => (none, 0)
  | a :: l => if (p a).fst then (some a, (p a).snd)
      else ((findC p l).fst, (p a).snd + (findC p l).snd)

/-- Kısa devreli "hepsi", sınanan elemanların bedeliyle. -/
def allC {α : Type*} (p : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (true, 0)
  | a :: l => if (p a).fst then ((allC p l).fst, (p a).snd + (allC p l).snd)
      else (false, (p a).snd)

omit [Field K] in
theorem findC_fst {α : Type*} (p : α → Bool × ℕ) : ∀ l : List α,
    (findC p l).fst = l.find? (fun a => (p a).fst)
  | [] => rfl
  | a :: l => by
      by_cases hp : (p a).fst
      · simp [findC, hp]
      · simp [findC, hp, findC_fst p l]

omit [Field K] in
theorem allC_fst {α : Type*} (p : α → Bool × ℕ) : ∀ l : List α,
    (allC p l).fst = l.all (fun a => (p a).fst)
  | [] => rfl
  | a :: l => by
      by_cases hp : (p a).fst
      · simp [allC, hp, allC_fst p l]
      · simp [allC, hp]

omit [Field K] in
theorem findC_snd_le {α : Type*} (p : α → Bool × ℕ) (c : ℕ) : ∀ l : List α,
    (∀ a ∈ l, (p a).snd ≤ c) → (findC p l).snd ≤ l.length * c
  | [], _ => by simp [findC]
  | a :: l, h => by
      have ih := findC_snd_le p c l (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have ha := h a List.mem_cons_self
      rw [List.length_cons, Nat.succ_mul]
      by_cases hp : (p a).fst
      · simp only [findC, hp, ↓reduceIte]
        omega
      · simp only [findC, hp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega

omit [Field K] in
theorem allC_snd_le {α : Type*} (p : α → Bool × ℕ) (c : ℕ) : ∀ l : List α,
    (∀ a ∈ l, (p a).snd ≤ c) → (allC p l).snd ≤ l.length * c
  | [], _ => by simp [allC]
  | a :: l, h => by
      have ih := allC_snd_le p c l (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have ha := h a List.mem_cons_self
      rw [List.length_cons, Nat.succ_mul]
      by_cases hp : (p a).fst
      · simp only [allC, hp, ↓reduceIte]
        omega
      · simp only [allC, hp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega

omit [Field K] in
theorem mem_of_findC {α : Type*} {p : α → Bool × ℕ} {l : List α} {a : α} {c : ℕ}
    (h : findC p l = (some a, c)) : a ∈ l := by
  have := congrArg Prod.fst h
  rw [findC_fst] at this
  exact List.mem_of_find?_eq_some this

variable [DecidableEq K]

/-- Sayaçlı sıfır sınaması. -/
def testC (cm : CostModel K) (x : ℕ → ℕ) (H : Formula K) : Bool × ℕ :=
  (decide ((evalC cm x H).fst ≠ 0), (evalC cm x H).snd + cm.test (evalC cm x H).fst)

theorem testC_fst (cm : CostModel K) (x : ℕ → ℕ) (H : Formula K) :
    (testC cm x H).fst = decide (evalAt x H ≠ 0) := by
  simp only [testC, evalC_fst]

omit [Field K] [DecidableEq K] in
/-- Noktanın koordinatlarını (yalnız `V` üzerinde) kurma bedeli. -/
def ptCost (cm : CostModel K) (V : List ℕ) (x : ℕ → ℕ) : ℕ := (V.map (fun j => cm.nat (x j))).sum

/-- Vuruş noktası sınaması: `σ + h`'de `v`. -/
def hitTestC (cm : CostModel K) (V : List ℕ) (v : Formula K) (σ h : ℕ → ℕ) : Bool × ℕ :=
  ((testC cm (fun j => h j + σ j) v).fst,
    ptCost cm V (fun j => h j + σ j) + (testC cm (fun j => h j + σ j) v).snd)

/-- Doğru taraması: `σ + t·h`'de `Qs`'nin hepsi. -/
def lineTestC (cm : CostModel K) (V : List ℕ) (Qs : List (Formula K)) (σ h : ℕ → ℕ) (t : ℕ) :
    Bool × ℕ :=
  ((allC (testC cm (fun j => σ j + t * h j)) Qs).fst,
    ptCost cm V (fun j => σ j + t * h j) + (allC (testC cm (fun j => σ j + t * h j)) Qs).snd)

/-- **Sayaçlı ortak nokta adımı.** `gate2` ile aynı hesap, bedeliyle. -/
def gate2C (cm : CostModel K) (k N : ℕ) (V : List ℕ) (v : Formula K) (σ : ℕ → ℕ)
    (Ps : List (Formula K)) : (Formula K × (ℕ → ℕ)) × ℕ :=
  match findC (hitTestC cm V v σ) (hitList2 k N V) with
  | (none, c1) => ((const 0, σ), c1)
  | (some h, c1) =>
      match findC (lineTestC cm V (Ps ++ [v]) σ h) (List.range (scanBound (Ps ++ [v]) + 1)) with
      | (none, c2) => ((v, σ), c1 + c2)
      | (some t, c2) => ((v, fun j => σ j + t * h j), c1 + c2)

theorem gate2C_fst (cm : CostModel K) (k N : ℕ) (V : List ℕ) (v : Formula K) (σ : ℕ → ℕ)
    (Ps : List (Formula K)) : (gate2C cm k N V v σ Ps).fst = gate2 k N V v σ Ps := by
  have e1 : (findC (hitTestC cm V v σ) (hitList2 k N V)).fst =
      (hitList2 k N V).find? (fun h => decide (evalAt (fun j => h j + σ j) v ≠ 0)) := by
    rw [findC_fst]
    simp only [hitTestC, testC_fst]
  rcases hf : findC (hitTestC cm V v σ) (hitList2 k N V) with ⟨_ | h, c1⟩
  · rw [hf] at e1
    simp only at e1
    simp only [gate2C, hf, gate2, ← e1]
  · rw [hf] at e1
    simp only at e1
    have e2 : (findC (lineTestC cm V (Ps ++ [v]) σ h)
        (List.range (scanBound (Ps ++ [v]) + 1))).fst =
        (List.range (scanBound (Ps ++ [v]) + 1)).find?
          (fun t => (Ps ++ [v]).all (fun H => decide (evalAt (fun j => σ j + t * h j) H ≠ 0))) := by
      rw [findC_fst]
      simp only [lineTestC, allC_fst, testC_fst]
    rcases hg : findC (lineTestC cm V (Ps ++ [v]) σ h) (List.range (scanBound (Ps ++ [v]) + 1))
      with ⟨_ | t, c2⟩
    · rw [hg] at e2
      simp only at e2
      simp only [gate2C, hf, hg, gate2, ← e1, ← e2]
    · rw [hg] at e2
      simp only at e2
      simp only [gate2C, hf, hg, gate2, ← e1, ← e2]

/-- **Sayaçlı algoritma** (`prep2` ile aynı hesap, bedeliyle). -/
def prep2C (cm : CostModel K) (k N : ℕ) (V : List ℕ) :
    Formula K → (ℕ → ℕ) → List (Formula K) → (Formula K × (ℕ → ℕ)) × ℕ
  | const c, σ, _ => ((const c, σ), 0)
  | leaf i a b, σ, Ps => gate2C cm k N V (leaf i a b) σ Ps
  | add α β L R, σ, Ps =>
      let rL := prep2C cm k N V L σ Ps
      let rR := prep2C cm k N V R rL.fst.snd (Ps ++ protect rL.fst.fst)
      let cv := combineAddC cm α β rL.fst.fst rR.fst.fst
      let g := gate2C cm k N V cv.fst rR.fst.snd
        (Ps ++ protect rL.fst.fst ++ protect rR.fst.fst)
      (g.fst, rL.snd + rR.snd + cv.snd + g.snd)
  | mul α β L R, σ, Ps =>
      let rL := prep2C cm k N V L σ Ps
      let rR := prep2C cm k N V R rL.fst.snd (Ps ++ protect rL.fst.fst)
      let cv := combineMulC cm α β rL.fst.fst rR.fst.fst
      let g := gate2C cm k N V cv.fst rR.fst.snd
        (Ps ++ protect rL.fst.fst ++ protect rR.fst.fst)
      (g.fst, rL.snd + rR.snd + cv.snd + g.snd)

theorem prep2C_fst (cm : CostModel K) (k N : ℕ) (V : List ℕ) :
    ∀ (G : Formula K) (σ : ℕ → ℕ) (Ps : List (Formula K)),
      (prep2C cm k N V G σ Ps).fst = prep2 k N V G σ Ps
  | const c, σ, Ps => rfl
  | leaf i a b, σ, Ps => gate2C_fst cm k N V _ σ Ps
  | add α β L R, σ, Ps => by
      simp only [prep2C, prep2, prep2C_fst cm k N V L, prep2C_fst cm k N V R, combineAddC_fst,
        gate2C_fst]
  | mul α β L R, σ, Ps => by
      simp only [prep2C, prep2, prep2C_fst cm k N V L, prep2C_fst cm k N V R, combineMulC_fst,
        gate2C_fst]

/-- **Uygulanan algoritma, sayaçla.** Sonuç, bedel. Bedel: doygun `N_eff` yinelemeleri
(her biri `≤ (n+1)²` değerli doğal sayı işlemi), işleme ve son sıfır sınaması. -/
def pitRun (cm : CostModel K) (F : Formula K) : Bool × ℕ :=
  let k := maxReads F
  let V := varList F
  let nn := satNKC k (V.length + 1)
  let r := prep2C cm k nn.fst V F (fun _ => 0) []
  match r.fst.fst with
  | const c => (decide (c = 0),
      nn.snd * cm.nat ((V.length + 1) * (V.length + 1)) + r.snd + cm.test c)
  | _ => (false, nn.snd * cm.nat ((V.length + 1) * (V.length + 1)) + r.snd)

/-- **Sayaçlı algoritmanın sonucu `pitDecide2`'dir** (her maliyet modelinde). -/
theorem pitRun_fst (cm : CostModel K) (F : Formula K) : (pitRun cm F).fst = pitDecide2 F := by
  unfold pitRun pitDecide2 neff satNK
  simp only [prep2C_fst]
  generalize (prep2 (maxReads F) (satNKC (maxReads F) ((varList F).length + 1)).fst (varList F) F
    (fun _ => 0) []).fst = G
  cases G <;> rfl

end Instr

section Cost

variable {K : Type*} [Field K] [DecidableEq K]

theorem sum_map_le_length {ι : Type*} (f : ι → ℕ) (c : ℕ) : ∀ l : List ι,
    (∀ a ∈ l, f a ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | a :: l, h => by
      have := sum_map_le_length f c l (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have := h a List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

omit [Field K] [DecidableEq K] in
theorem ptCost_le (cm : CostModel K) (V : List ℕ) (x : ℕ → ℕ) (c M : ℕ) (hx : ∀ j, x j ≤ M)
    (hnat : ∀ m ≤ M, cm.nat m ≤ c) : ptCost cm V x ≤ V.length * c :=
  sum_map_le_length _ c V (fun j _ => hnat _ (hx j))

omit [Field K] [DecidableEq K] in
theorem scanBound_le (Qs : List (Formula K)) (s : ℕ) (h : ∀ H ∈ Qs, fsize H ≤ s) :
    scanBound Qs ≤ Qs.length * s :=
  sum_map_le_length _ s Qs (fun H hH => le_trans (nLeaves_le_fsize H) (h H hH))

/-- Kapının noktayı nasıl değiştirdiği: ya değişmez ya `σ + t·h`, `t ≤ B`, `h` vuruş noktası. -/
theorem gate2_snd_cases (k N : ℕ) (V : List ℕ) (v : Formula K) (σ : ℕ → ℕ)
    (Ps : List (Formula K)) :
    (gate2 k N V v σ Ps).snd = σ ∨ ∃ t h, t ≤ scanBound (Ps ++ [v]) ∧ h ∈ hitList2 k N V ∧
      (gate2 k N V v σ Ps).snd = fun j => σ j + t * h j := by
  rcases hf : (hitList2 k N V).find? (fun h => decide (evalAt (fun j => h j + σ j) v ≠ 0))
    with _ | h
  · left
    simp only [gate2, hf]
  · rcases ht : (List.range (scanBound (Ps ++ [v]) + 1)).find?
        (fun t => (Ps ++ [v]).all (fun H => decide (evalAt (fun j => σ j + t * h j) H ≠ 0)))
      with _ | t
    · left
      simp only [gate2, hf, ht]
    · right
      refine ⟨t, h, ?_, List.mem_of_find?_eq_some hf, by simp only [gate2, hf, ht]⟩
      have := List.mem_of_find?_eq_some ht
      rw [List.mem_range] at this
      omega

/-- **Tarama sınırı (C).** Güncellemede `t ≤ s²` ve koordinat artışı `≤ s²·k`. -/
theorem gate2_snd_le (k N : ℕ) (V : List ℕ) (v : Formula K) (σ : ℕ → ℕ)
    (Qs : List (Formula K)) (s : ℕ) (hQ : ∀ H ∈ Qs ++ [v], fsize H ≤ s)
    (hlen : (Qs ++ [v]).length ≤ s) (j : ℕ) :
    (gate2 k N V v σ Qs).snd j ≤ σ j + s * s * k := by
  rcases gate2_snd_cases k N V v σ Qs with h | ⟨t, h, ht, hh, he⟩
  · rw [h]
    exact Nat.le_add_right _ _
  · rw [he]
    have h1 := scanBound_le _ s hQ
    have h2 : t ≤ s * s := le_trans ht (le_trans h1 (Nat.mul_le_mul_right s hlen))
    have h3 := le_of_mem_hitList2 hh j
    exact Nat.add_le_add_left (Nat.mul_le_mul h2 h3) _

theorem gate2C_cost (cm : CostModel K) (c : ℕ) (Good : Formula K → Prop) (k N : ℕ)
    (V : List ℕ) (s M : ℕ) (hns : V.length ≤ s)
    (hev : ∀ H, Good H → ∀ x : ℕ → ℕ, (∀ j, x j ≤ M) → (testC cm x H).snd ≤ 4 * fsize H * c)
    (hnat : ∀ m ≤ M, cm.nat m ≤ c) (v : Formula K) (σ : ℕ → ℕ) (Qs : List (Formula K))
    (hv : Good v) (hvs : fsize v ≤ s) (hQ : ∀ H ∈ Qs, Good H ∧ fsize H ≤ s)
    (hlen : Qs.length + 1 ≤ s) (hσ : ∀ j, σ j + s * s * k ≤ M) :
    (gate2C cm k N V v σ Qs).snd ≤
      c * (5 * s * (hitList2 k N V).length + 5 * s * s * (s * s + 1)) := by
  have hs1 : 1 ≤ s := by omega
  have hks : k ≤ s * s * k := Nat.le_mul_of_pos_left k (Nat.mul_pos hs1 hs1)
  have hQv : ∀ H ∈ Qs ++ [v], Good H ∧ fsize H ≤ s := by
    intro H hH
    rcases List.mem_append.mp hH with h | h
    · exact hQ H h
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨hv, hvs⟩
  have hlen' : (Qs ++ [v]).length ≤ s := by simpa using hlen
  have hhit : ∀ h ∈ hitList2 k N V, (hitTestC cm V v σ h).snd ≤ 5 * s * c := by
    intro h hh
    have hx : ∀ j, h j + σ j ≤ M := fun j => by
      have := le_of_mem_hitList2 hh j
      have := hσ j
      omega
    have h1 := ptCost_le cm V _ c M hx hnat
    have h2 := hev v hv _ hx
    have h3 : V.length * c ≤ s * c := Nat.mul_le_mul_right c hns
    have h4 : 4 * fsize v * c ≤ 4 * s * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left 4 hvs)
    simp only [hitTestC]
    nlinarith
  have hf := findC_snd_le (hitTestC cm V v σ) (5 * s * c) (hitList2 k N V) hhit
  rcases hfr : findC (hitTestC cm V v σ) (hitList2 k N V) with ⟨_ | h, c1⟩
  · rw [hfr] at hf
    simp only [gate2C, hfr]
    simp only at hf
    have e : (hitList2 k N V).length * (5 * s * c) = c * (5 * s * (hitList2 k N V).length) := by
      ring
    rw [Nat.mul_add]
    omega
  · rw [hfr] at hf
    simp only at hf
    have hh : h ∈ hitList2 k N V := mem_of_findC hfr
    have hB : scanBound (Qs ++ [v]) ≤ s * s :=
      le_trans (scanBound_le _ s (fun H hH => (hQv H hH).2)) (Nat.mul_le_mul_right s hlen')
    have hline : ∀ t ∈ List.range (scanBound (Qs ++ [v]) + 1),
        (lineTestC cm V (Qs ++ [v]) σ h t).snd ≤ 5 * s * s * c := by
      intro t ht
      rw [List.mem_range] at ht
      have hx : ∀ j, σ j + t * h j ≤ M := fun j => by
        have h1 : t ≤ s * s := by omega
        have := Nat.mul_le_mul h1 (le_of_mem_hitList2 hh j)
        have := hσ j
        omega
      have h1 := ptCost_le cm V _ c M hx hnat
      have h2 := allC_snd_le (testC cm (fun j => σ j + t * h j)) (4 * s * c) (Qs ++ [v])
        (fun H hH => le_trans (hev H (hQv H hH).1 _ hx)
          (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 4 (hQv H hH).2)))
      have h3 : V.length * c ≤ s * c := Nat.mul_le_mul_right c hns
      have h4 : (Qs ++ [v]).length * (4 * s * c) ≤ s * (4 * s * c) :=
        Nat.mul_le_mul_right _ hlen'
      have h5 : s * c ≤ s * s * c := by nlinarith
      simp only [lineTestC]
      nlinarith
    have hg := findC_snd_le (lineTestC cm V (Qs ++ [v]) σ h) (5 * s * s * c)
      (List.range (scanBound (Qs ++ [v]) + 1)) hline
    rw [List.length_range] at hg
    have hg' : (scanBound (Qs ++ [v]) + 1) * (5 * s * s * c) ≤ (s * s + 1) * (5 * s * s * c) :=
      Nat.mul_le_mul_right _ (by omega)
    rcases hgr : findC (lineTestC cm V (Qs ++ [v]) σ h) (List.range (scanBound (Qs ++ [v]) + 1))
      with ⟨_ | t, c2⟩
    · rw [hgr] at hg
      simp only at hg
      simp only [gate2C, hfr, hgr]
      have e : (hitList2 k N V).length * (5 * s * c) = c * (5 * s * (hitList2 k N V).length) := by
        ring
      have e2 : (s * s + 1) * (5 * s * s * c) = c * (5 * s * s * (s * s + 1)) := by ring
      rw [Nat.mul_add]
      omega
    · rw [hgr] at hg
      simp only at hg
      simp only [gate2C, hfr, hgr]
      have e : (hitList2 k N V).length * (5 * s * c) = c * (5 * s * (hitList2 k N V).length) := by
        ring
      have e2 : (s * s + 1) * (5 * s * s * c) = c * (5 * s * s * (s * s + 1)) := by ring
      rw [Nat.mul_add]
      omega

/-- Kapı başına bedel çarpanı. -/
def gateB (s Lh : ℕ) : ℕ := 5 * s * Lh + 5 * s * s * (s * s + 1) + 5

/-- Katlamanın bedeli (işlenmiş çocuklarla). -/
noncomputable def combCost (cm : CostModel K) : Formula K → ℕ
  | add α β L R => (combineAddC cm α β (proc L) (proc R)).snd
  | mul α β L R => (combineMulC cm α β (proc L) (proc R)).snd
  | _ => 0

theorem mul_add_le_of_succ_le {a b X : ℕ} (h : a + 1 ≤ b) : a * X + X ≤ b * X := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

/-- **Genel maliyet teoremi.** İşlem başına bedel `≤ c` iken (iyi formüller ve `≤ M`
koordinatlar için) toplam bedel `≤ fsize G · c · gateB`; nokta koordinatları büyümesi
`fsize G · s²·k` ile sınırlı. -/
theorem prep2C_cost [CharZero K] (cm : CostModel K) (c : ℕ) (Good : Formula K → Prop)
    (k N : ℕ) (V : List ℕ) (hVn : V.Nodup) (hN : ∀ j ≤ V.length, j < NK k → j < N)
    (s M : ℕ) (hns : V.length ≤ s) (hM : s * s * s * k + k ≤ M)
    (hGsub : ∀ H, Good H → ∀ H' ∈ H.subs, Good H')
    (hev : ∀ H, Good H → ∀ x : ℕ → ℕ, (∀ j, x j ≤ M) → (testC cm x H).snd ≤ 4 * fsize H * c)
    (hnat : ∀ m ≤ M, cm.nat m ≤ c) :
    ∀ (G : Formula K) (σ : ℕ → ℕ) (Ps : List (Formula K)) (u : ℕ),
      G.ReadK k → (∀ j ∈ G.leafVars, j ∈ V) → (∀ H ∈ Ps, evalAt σ H ≠ 0) →
      (∀ H ∈ Ps, Good H ∧ fsize H ≤ s) → Ps.length ≤ u → (∀ j, σ j ≤ u * (s * s * k)) →
      u + fsize G ≤ s →
      (∀ G' ∈ G.subs, Good (procIn G') ∧ Good (proc G') ∧ combCost cm G' ≤ 5 * c) →
      (prep2C cm k N V G σ Ps).snd ≤ fsize G * (c * gateB s (hitList2 k N V).length) ∧
      ∀ j, (prep2 k N V G σ Ps).snd j ≤ (u + fsize G) * (s * s * k)
  | const _, σ, Ps, u, _, _, _, _, _, hσ, _, _ => by
      refine ⟨by simp [prep2C], fun j => ?_⟩
      simp only [prep2]
      exact le_trans (hσ j) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  | leaf i a b, σ, Ps, u, hk, hV, hP, hPg, hPl, hσ, hu, hg => by
      have hf1 : fsize (leaf i a b : Formula K) = 1 := rfl
      rw [hf1] at hu ⊢
      have hgood : Good (leaf i a b) := by
        have := (hg _ (mem_subs_self _)).1
        simpa [procIn] using this
      have hσ' : ∀ j, σ j + s * s * k ≤ M := fun j => by
        have h1 := hσ j
        have h2 : u * (s * s * k) + s * s * k ≤ s * (s * s * k) := mul_add_le_of_succ_le hu
        have h3 : s * (s * s * k) = s * s * s * k := by ring
        omega
      have hgate := gate2C_cost cm c Good k N V s M hns hev hnat (leaf i a b) σ Ps hgood
        (by simp [fsize]; omega) hPg (by omega) hσ'
      refine ⟨?_, fun j => ?_⟩
      · simp only [prep2C]
        unfold gateB
        nlinarith
      · simp only [prep2]
        have h1 := gate2_snd_le k N V (leaf i a b) σ Ps s (by
          intro H hH
          rcases List.mem_append.mp hH with h | h
          · exact (hPg H h).2
          · rw [List.mem_singleton] at h
            subst h
            simp [fsize]
            omega) (by simp; omega) j
        have h2 := hσ j
        have h3 : u * (s * s * k) + s * s * k = (u + 1) * (s * s * k) := by ring
        omega
  | add α β L R, σ, Ps, u, hk, hV, hP, hPg, hPl, hσ, hu, hg => by
      have hfG : fsize (add α β L R) = fsize L + fsize R + 1 := rfl
      have hVL : ∀ j ∈ L.leafVars, j ∈ V := fun j hj => hV j (mem_leafVars_add.mpr (Or.inl hj))
      have hVR : ∀ j ∈ R.leafVars, j ∈ V := fun j hj => hV j (mem_leafVars_add.mpr (Or.inr hj))
      have hkL := readK_add_left hk
      have hkR := readK_add_right hk
      have hgL : ∀ G' ∈ L.subs, Good (procIn G') ∧ Good (proc G') ∧ combCost cm G' ≤ 5 * c :=
        fun G' h => hg G' (by simp [subs, h])
      have hgR : ∀ G' ∈ R.subs, Good (procIn G') ∧ Good (proc G') ∧ combCost cm G' ≤ 5 * c :=
        fun G' h => hg G' (by simp [subs, h])
      have IL := prep2_spec k N V hVn hN L σ Ps hkL hVL hP
      have EL := prep2_fst_eq_proc k N V hVn hN L σ Ps hkL hVL hP
      obtain ⟨cL, sL⟩ := prep2C_cost cm c Good k N V hVn hN s M hns hM hGsub hev hnat L σ Ps u
        hkL hVL hP hPg hPl hσ (by omega) hgL
      have hPg' : ∀ H ∈ Ps ++ protect (prep2 k N V L σ Ps).fst, Good H ∧ fsize H ≤ s := by
        intro H hH
        rcases List.mem_append.mp hH with h | h
        · exact hPg H h
        · rw [EL] at h
          have hsub := mem_subs_of_mem_protect h
          refine ⟨hGsub _ (hgL L (mem_subs_self L)).2.1 H hsub, ?_⟩
          have := fsize_le_of_mem_subs hsub
          have := fsize_proc L
          omega
      have hPl' : (Ps ++ protect (prep2 k N V L σ Ps).fst).length ≤ u + fsize L := by
        rw [List.length_append, EL]
        have := length_protect_le (proc L)
        have := fsize_proc L
        omega
      have IR := prep2_spec k N V hVn hN R (prep2 k N V L σ Ps).snd
        (Ps ++ protect (prep2 k N V L σ Ps).fst) hkR hVR IL.prot
      have ER := prep2_fst_eq_proc k N V hVn hN R (prep2 k N V L σ Ps).snd
        (Ps ++ protect (prep2 k N V L σ Ps).fst) hkR hVR IL.prot
      obtain ⟨cR, sR⟩ := prep2C_cost cm c Good k N V hVn hN s M hns hM hGsub hev hnat R
        (prep2 k N V L σ Ps).snd (Ps ++ protect (prep2 k N V L σ Ps).fst) (u + fsize L)
        hkR hVR IL.prot hPg' hPl' sL (by omega) hgR
      have hQ : ∀ H ∈ Ps ++ protect (prep2 k N V L σ Ps).fst ++
          protect (prep2 k N V R (prep2 k N V L σ Ps).snd
            (Ps ++ protect (prep2 k N V L σ Ps).fst)).fst, Good H ∧ fsize H ≤ s := by
        intro H hH
        rcases List.mem_append.mp hH with h | h
        · exact hPg' H h
        · rw [ER] at h
          have hsub := mem_subs_of_mem_protect h
          refine ⟨hGsub _ (hgR R (mem_subs_self R)).2.1 H hsub, ?_⟩
          have := fsize_le_of_mem_subs hsub
          have := fsize_proc R
          omega
      have hQl : (Ps ++ protect (prep2 k N V L σ Ps).fst ++
          protect (prep2 k N V R (prep2 k N V L σ Ps).snd
            (Ps ++ protect (prep2 k N V L σ Ps).fst)).fst).length ≤ u + fsize L + fsize R := by
        rw [List.length_append, ER]
        have := length_protect_le (proc R)
        have := fsize_proc R
        omega
      have hvG : Good (procIn (add α β L R)) := (hg _ (mem_subs_self _)).1
      have hvs : fsize (procIn (add α β L R)) ≤ s := by
        have := fsize_procIn (add α β L R)
        omega
      have hσR : ∀ j, (prep2 k N V R (prep2 k N V L σ Ps).snd
          (Ps ++ protect (prep2 k N V L σ Ps).fst)).snd j + s * s * k ≤ M := fun j => by
        have h1 := sR j
        have h2 : (u + fsize L + fsize R) * (s * s * k) + s * s * k ≤ s * (s * s * k) :=
          mul_add_le_of_succ_le (by omega)
        have h3 : s * (s * s * k) = s * s * s * k := by ring
        omega
      have hcomb := (hg _ (mem_subs_self _)).2.2
      simp only [combCost] at hcomb
      refine ⟨?_, fun j => ?_⟩
      · simp only [prep2C, prep2C_fst]
        rw [ER, EL] at *
        have hv : (combineAddC cm α β (proc L) (proc R)).fst = procIn (add α β L R) := by
          rw [combineAddC_fst]
          rfl
        have hgate := gate2C_cost cm c Good k N V s M hns hev hnat
          (combineAddC cm α β (proc L) (proc R)).fst _ _ (by rw [hv]; exact hvG)
          (by rw [hv]; exact hvs) hQ (by omega) hσR
        rw [hfG]
        unfold gateB at *
        nlinarith
      · simp only [prep2]
        set rL := prep2 k N V L σ Ps with hrL
        set rR := prep2 k N V R rL.snd (Ps ++ protect rL.fst) with hrR
        have h1 := gate2_snd_le k N V (combineAdd α β rL.fst rR.fst) rR.snd
          (Ps ++ protect rL.fst ++ protect rR.fst) s (by
            intro H hH
            rcases List.mem_append.mp hH with h | h
            · exact (hQ H h).2
            · rw [List.mem_singleton] at h
              subst h
              rw [ER, EL]
              exact hvs) (by rw [List.length_append, List.length_singleton]; omega) j
        have h2 := sR j
        have h3 : (u + fsize L + fsize R) * (s * s * k) + s * s * k =
            (u + (fsize L + fsize R + 1)) * (s * s * k) := by ring
        rw [hfG]
        omega
  | mul α β L R, σ, Ps, u, hk, hV, hP, hPg, hPl, hσ, hu, hg => by
      have hfG : fsize (mul α β L R) = fsize L + fsize R + 1 := rfl
      have hVL : ∀ j ∈ L.leafVars, j ∈ V := fun j hj => hV j (mem_leafVars_mul.mpr (Or.inl hj))
      have hVR : ∀ j ∈ R.leafVars, j ∈ V := fun j hj => hV j (mem_leafVars_mul.mpr (Or.inr hj))
      have hkL := readK_mul_left hk
      have hkR := readK_mul_right hk
      have hgL : ∀ G' ∈ L.subs, Good (procIn G') ∧ Good (proc G') ∧ combCost cm G' ≤ 5 * c :=
        fun G' h => hg G' (by simp [subs, h])
      have hgR : ∀ G' ∈ R.subs, Good (procIn G') ∧ Good (proc G') ∧ combCost cm G' ≤ 5 * c :=
        fun G' h => hg G' (by simp [subs, h])
      have IL := prep2_spec k N V hVn hN L σ Ps hkL hVL hP
      have EL := prep2_fst_eq_proc k N V hVn hN L σ Ps hkL hVL hP
      obtain ⟨cL, sL⟩ := prep2C_cost cm c Good k N V hVn hN s M hns hM hGsub hev hnat L σ Ps u
        hkL hVL hP hPg hPl hσ (by omega) hgL
      have hPg' : ∀ H ∈ Ps ++ protect (prep2 k N V L σ Ps).fst, Good H ∧ fsize H ≤ s := by
        intro H hH
        rcases List.mem_append.mp hH with h | h
        · exact hPg H h
        · rw [EL] at h
          have hsub := mem_subs_of_mem_protect h
          refine ⟨hGsub _ (hgL L (mem_subs_self L)).2.1 H hsub, ?_⟩
          have := fsize_le_of_mem_subs hsub
          have := fsize_proc L
          omega
      have hPl' : (Ps ++ protect (prep2 k N V L σ Ps).fst).length ≤ u + fsize L := by
        rw [List.length_append, EL]
        have := length_protect_le (proc L)
        have := fsize_proc L
        omega
      have IR := prep2_spec k N V hVn hN R (prep2 k N V L σ Ps).snd
        (Ps ++ protect (prep2 k N V L σ Ps).fst) hkR hVR IL.prot
      have ER := prep2_fst_eq_proc k N V hVn hN R (prep2 k N V L σ Ps).snd
        (Ps ++ protect (prep2 k N V L σ Ps).fst) hkR hVR IL.prot
      obtain ⟨cR, sR⟩ := prep2C_cost cm c Good k N V hVn hN s M hns hM hGsub hev hnat R
        (prep2 k N V L σ Ps).snd (Ps ++ protect (prep2 k N V L σ Ps).fst) (u + fsize L)
        hkR hVR IL.prot hPg' hPl' sL (by omega) hgR
      have hQ : ∀ H ∈ Ps ++ protect (prep2 k N V L σ Ps).fst ++
          protect (prep2 k N V R (prep2 k N V L σ Ps).snd
            (Ps ++ protect (prep2 k N V L σ Ps).fst)).fst, Good H ∧ fsize H ≤ s := by
        intro H hH
        rcases List.mem_append.mp hH with h | h
        · exact hPg' H h
        · rw [ER] at h
          have hsub := mem_subs_of_mem_protect h
          refine ⟨hGsub _ (hgR R (mem_subs_self R)).2.1 H hsub, ?_⟩
          have := fsize_le_of_mem_subs hsub
          have := fsize_proc R
          omega
      have hQl : (Ps ++ protect (prep2 k N V L σ Ps).fst ++
          protect (prep2 k N V R (prep2 k N V L σ Ps).snd
            (Ps ++ protect (prep2 k N V L σ Ps).fst)).fst).length ≤ u + fsize L + fsize R := by
        rw [List.length_append, ER]
        have := length_protect_le (proc R)
        have := fsize_proc R
        omega
      have hvG : Good (procIn (mul α β L R)) := (hg _ (mem_subs_self _)).1
      have hvs : fsize (procIn (mul α β L R)) ≤ s := by
        have := fsize_procIn (mul α β L R)
        omega
      have hσR : ∀ j, (prep2 k N V R (prep2 k N V L σ Ps).snd
          (Ps ++ protect (prep2 k N V L σ Ps).fst)).snd j + s * s * k ≤ M := fun j => by
        have h1 := sR j
        have h2 : (u + fsize L + fsize R) * (s * s * k) + s * s * k ≤ s * (s * s * k) :=
          mul_add_le_of_succ_le (by omega)
        have h3 : s * (s * s * k) = s * s * s * k := by ring
        omega
      have hcomb := (hg _ (mem_subs_self _)).2.2
      simp only [combCost] at hcomb
      refine ⟨?_, fun j => ?_⟩
      · simp only [prep2C, prep2C_fst]
        rw [ER, EL] at *
        have hv : (combineMulC cm α β (proc L) (proc R)).fst = procIn (mul α β L R) := by
          rw [combineMulC_fst]
          rfl
        have hgate := gate2C_cost cm c Good k N V s M hns hev hnat
          (combineMulC cm α β (proc L) (proc R)).fst _ _ (by rw [hv]; exact hvG)
          (by rw [hv]; exact hvs) hQ (by omega) hσR
        rw [hfG]
        unfold gateB at *
        nlinarith
      · simp only [prep2]
        set rL := prep2 k N V L σ Ps with hrL
        set rR := prep2 k N V R rL.snd (Ps ++ protect rL.fst) with hrR
        have h1 := gate2_snd_le k N V (combineMul α β rL.fst rR.fst) rR.snd
          (Ps ++ protect rL.fst ++ protect rR.fst) s (by
            intro H hH
            rcases List.mem_append.mp hH with h | h
            · exact (hQ H h).2
            · rw [List.mem_singleton] at h
              subst h
              rw [ER, EL]
              exact hvs) (by rw [List.length_append, List.length_singleton]; omega) j
        have h2 := sR j
        have h3 : (u + fsize L + fsize R) * (s * s * k) + s * s * k =
            (u + (fsize L + fsize R + 1)) * (s * s * k) := by ring
        rw [hfG]
        omega

end Cost

section RunCost

variable {K : Type*} [Field K] [DecidableEq K]

omit [Field K] [DecidableEq K] in
theorem length_varList (F : Formula K) : (varList F).length = F.leafVars.card :=
  Finset.length_sort _

omit [Field K] [DecidableEq K] in
theorem length_varList_le (F : Formula K) : (varList F).length ≤ fsize F := by
  rw [length_varList]
  exact card_leafVars_le F

theorem M_bound (s k : ℕ) : s * s * s * k + k ≤ (s + 1) ^ 3 * (k + 1) := by
  have h : s * s * s + 1 ≤ (s + 1) ^ 3 := by
    have : (s + 1) ^ 3 = s * s * s + 3 * (s * s) + 3 * s + 1 := by ring
    omega
  calc s * s * s * k + k ≤ (s * s * s + 1) * (k + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
    _ ≤ (s + 1) ^ 3 * (k + 1) := Nat.mul_le_mul_right _ h

/-- **Uygulanan algoritmanın toplam bedeli (genel model).** İşlem başı bedel `≤ c` ise. -/
theorem pitRun_cost [CharZero K] (cm : CostModel K) (c : ℕ) (Good : Formula K → Prop)
    (F : Formula K) (hGsub : ∀ H, Good H → ∀ H' ∈ H.subs, Good H')
    (hev : ∀ H, Good H → ∀ x : ℕ → ℕ, (∀ j, x j ≤ (fsize F + 1) ^ 3 * (maxReads F + 1)) →
      (testC cm x H).snd ≤ 4 * fsize H * c)
    (hnat : ∀ m ≤ (fsize F + 1) ^ 3 * (maxReads F + 1), cm.nat m ≤ c)
    (hgood : ∀ G' ∈ F.subs, Good (procIn G') ∧ Good (proc G') ∧ combCost cm G' ≤ 5 * c) :
    (pitRun cm F).snd ≤ (maxReads F + 6) * ((varList F).length + 1) * c +
      fsize F * (c * gateB (fsize F)
        (hitList2 (maxReads F) (neff (maxReads F) (varList F).length) (varList F)).length) +
      4 * c := by
  have hN : ∀ j ≤ (varList F).length, j < NK (maxReads F) →
      j < neff (maxReads F) (varList F).length := fun j hj h => (lt_neff_iff hj).mpr h
  have hns := length_varList_le F
  obtain ⟨hc, -⟩ := prep2C_cost cm c Good (maxReads F) (neff (maxReads F) (varList F).length)
    (varList F) (varList_nodup F) hN (fsize F) _ hns (M_bound _ _) hGsub hev hnat F
    (fun _ => 0) [] 0 (readK_maxReads F) (fun j hj => mem_varList.mpr hj) (by simp) (by simp)
    (by simp) (by simp) (by simp) hgood
  have hp : (prep2 (maxReads F) (satNKC (maxReads F) ((varList F).length + 1)).fst (varList F) F
      (fun _ => 0) []).fst = proc F :=
    prep2_fst_eq_proc (maxReads F) (neff (maxReads F) (varList F).length) (varList F)
      (varList_nodup F) hN F (fun _ => 0) [] (readK_maxReads F) (fun j hj => mem_varList.mpr hj)
      (by simp)
  have htest : ∀ c', proc F = const c' → cm.test c' ≤ 4 * c := by
    intro c' h
    have := hev (proc F) (hgood F (mem_subs_self F)).2.1 (fun _ => 0) (fun _ => Nat.zero_le _)
    rw [h] at this
    simpa [testC, evalC, fsize] using this
  have hsteps := satNK_steps_le (maxReads F) ((varList F).length + 1)
  have hnn : cm.nat (((varList F).length + 1) * ((varList F).length + 1)) ≤ c := by
    apply hnat
    have h1 : ((varList F).length + 1) * ((varList F).length + 1) ≤ (fsize F + 1) * (fsize F + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (fsize F + 1) * (fsize F + 1) ≤ (fsize F + 1) ^ 3 := by
      rw [pow_succ, sq]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h3 : (fsize F + 1) ^ 3 ≤ (fsize F + 1) ^ 3 * (maxReads F + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h1 : (satNKC (maxReads F) ((varList F).length + 1)).snd *
      cm.nat (((varList F).length + 1) * ((varList F).length + 1)) ≤
      (maxReads F + 6) * ((varList F).length + 1) * c := Nat.mul_le_mul hsteps hnn
  unfold pitRun
  dsimp only
  rw [prep2C_fst, hp]
  have hc' : (prep2C cm (maxReads F) (satNKC (maxReads F) ((varList F).length + 1)).fst
      (varList F) F (fun _ => 0) []).snd ≤ fsize F * (c * gateB (fsize F)
        (hitList2 (maxReads F) (neff (maxReads F) (varList F).length) (varList F)).length) := hc
  cases hq : proc F with
  | const c' =>
      have := htest c' hq
      simp only
      omega
  | leaf i a b =>
      simp only
      omega
  | add α β L R =>
      simp only
      omega
  | mul α β L R =>
      simp only
      omega

theorem testC_unit_le (x : ℕ → ℕ) (H : Formula K) :
    (testC (unitCM K) x H).snd ≤ 4 * fsize H * 1 := by
  have h1 := evalC_unit_le x H
  have h2 := one_le_fsize H
  simp only [testC, unitCM_test]
  omega

theorem combCost_unit_le (G : Formula K) : combCost (unitCM K) G ≤ 5 * 1 := by
  cases G with
  | add α β L R => exact combineAddC_unit_le α β _ _
  | mul α β L R => exact combineMulC_unit_le α β _ _
  | leaf _ _ _ => simp [combCost]
  | const _ => simp [combCost]

/-- **İşlem sayısı (soyut cisim modeli).** Her cisim işlemi, dönüşüm, sıfır sınaması ve
koordinat işlemi 1 birim. -/
theorem pitRun_unit_le [CharZero K] (F : Formula K) :
    (pitRun (unitCM K) F).snd ≤ (maxReads F + 6) * ((varList F).length + 1) +
      fsize F * gateB (fsize F)
        (hitList2 (maxReads F) (neff (maxReads F) (varList F).length) (varList F)).length + 4 := by
  have := pitRun_cost (unitCM K) 1 (fun _ => True) F (fun _ _ _ _ => trivial)
    (fun H _ x _ => testC_unit_le x H) (fun _ _ => le_rfl)
    (fun G' _ => ⟨trivial, trivial, combCost_unit_le G'⟩)
  simpa using this

/-- Sabit `k` için `s`'de polinom: `C_k · (s+1)^(NK k + 5)`. -/
def unitPoly (k s : ℕ) : ℕ := (k + 25 + 5 * NK k * (k + 1) ^ NK k) * (s + 1) ^ (NK k + 5)

omit [Field K] [DecidableEq K] in
theorem unit_arith (k s n L : ℕ) (hn : n ≤ s)
    (hL : L ≤ NK k * ((s + 1) * (k + 1)) ^ NK k) :
    (k + 6) * (n + 1) + s * gateB s L + 4 ≤ unitPoly k s := by
  set E := NK k with hE
  set A := (k + 1) ^ E with hA
  set B := (s + 1) ^ E with hB
  set P := (s + 1) ^ (E + 5) with hP
  have hPB : P = B * (s + 1) ^ 5 := by rw [hP, hB, pow_add]
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hS5 : (s + 1) ^ 5 ≤ P := by rw [hPB]; exact Nat.le_mul_of_pos_left _ hB1
  have hS1 : s + 1 ≤ (s + 1) ^ 5 := by
    calc s + 1 = (s + 1) ^ 1 := (pow_one _).symm
      _ ≤ (s + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hS2 : (s + 1) ^ 2 ≤ (s + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hL' : L ≤ E * (B * A) := by
    rw [Nat.mul_pow] at hL
    exact hL
  have t1 : (k + 6) * (n + 1) ≤ (k + 6) * P :=
    Nat.mul_le_mul_left _ (le_trans (by omega) (le_trans hS1 hS5))
  have hss : s * s ≤ (s + 1) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have t2 : s * (5 * s * L) ≤ 5 * E * A * P := by
    calc s * (5 * s * L) = 5 * (s * s) * L := by ring
      _ ≤ 5 * (s + 1) ^ 2 * (E * (B * A)) := Nat.mul_le_mul (Nat.mul_le_mul_left 5 hss) hL'
      _ = 5 * E * A * (B * (s + 1) ^ 2) := by ring
      _ ≤ 5 * E * A * P := by
          rw [hPB]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS2)
  have t3 : s * (5 * s * s * (s * s + 1)) ≤ 5 * P := by
    calc s * (5 * s * s * (s * s + 1)) = 5 * (s * s * s * (s * s + 1)) := by ring
      _ ≤ 5 * ((s + 1) * (s + 1) * (s + 1) * ((s + 1) * (s + 1))) := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
          nlinarith
      _ = 5 * (s + 1) ^ 5 := by ring
      _ ≤ 5 * P := Nat.mul_le_mul_left _ hS5
  have t4 : s * 5 ≤ 5 * P := by
    have : s ≤ P := le_trans (by omega) (le_trans hS1 hS5)
    omega
  have hP1 : 1 ≤ P := le_trans (by omega) (le_trans hS1 hS5)
  have hg : s * gateB s L = s * (5 * s * L) + s * (5 * s * s * (s * s + 1)) + s * 5 := by
    unfold gateB
    ring
  rw [hg]
  unfold unitPoly
  rw [← hE, ← hA, ← hP]
  nlinarith

/-- **İşlem sayısı polinomdur (E, soyut model).** -/
theorem pitRun_unit_poly [CharZero K] (F : Formula K) :
    (pitRun (unitCM K) F).snd ≤ unitPoly (maxReads F) (fsize F) := by
  have h0 := pitRun_unit_le F
  have hn := length_varList_le F
  have hL : (hitList2 (maxReads F) (neff (maxReads F) (varList F).length) (varList F)).length ≤
      NK (maxReads F) * ((fsize F + 1) * (maxReads F + 1)) ^ NK (maxReads F) := by
    refine le_trans (length_hitList2_le _ _ _) ?_
    have hNE := neff_le (maxReads F) (varList F).length
    apply Nat.mul_le_mul hNE
    calc (((varList F).length + 1) * (maxReads F + 1)) ^ neff (maxReads F) (varList F).length
        ≤ ((fsize F + 1) * (maxReads F + 1)) ^ neff (maxReads F) (varList F).length :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
      _ ≤ ((fsize F + 1) * (maxReads F + 1)) ^ NK (maxReads F) :=
          Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hNE
  exact le_trans h0 (unit_arith _ _ _ _ hn hL)

/-- **Koordinat sınırı (C).** Son ortak noktanın her koordinatı `≤ k·s³`; her kapı en çok
bir güncelleme yapar (`≤ s` güncelleme) ve her güncellemede `t ≤ s²` (`gate2_snd_le`). -/
theorem prep2_coord_le [CharZero K] (F : Formula K) (j : ℕ) :
    (prep2 (maxReads F) (neff (maxReads F) (varList F).length) (varList F) F (fun _ => 0)
      []).snd j ≤ maxReads F * fsize F ^ 3 := by
  have hN : ∀ j ≤ (varList F).length, j < NK (maxReads F) →
      j < neff (maxReads F) (varList F).length := fun j hj h => (lt_neff_iff hj).mpr h
  have := (prep2C_cost (unitCM K) 1 (fun _ => True) (maxReads F)
    (neff (maxReads F) (varList F).length) (varList F) (varList_nodup F) hN (fsize F) _
    (length_varList_le F) (M_bound _ _) (fun _ _ _ _ => trivial)
    (fun H _ x _ => testC_unit_le x H) (fun _ _ => le_rfl) F (fun _ => 0) [] 0
    (readK_maxReads F) (fun j hj => mem_varList.mpr hj) (by simp) (by simp) (by simp)
    (by simp) (by simp) (fun G' _ => ⟨trivial, trivial, combCost_unit_le G'⟩)).2 j
  have e : (0 + fsize F) * (fsize F * fsize F * maxReads F) = maxReads F * fsize F ^ 3 := by ring
  omega

end RunCost

end Formula

end NexusPit
