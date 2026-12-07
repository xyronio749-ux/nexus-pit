import NexusPit.Leaves
import NexusPit.Conflict
import Mathlib.Data.List.Infix

/-!
NEXUS-PIT — NX-086 madde 8: yan alt ağaç kökleri, somut kutular, seçilmiş değişkenler.

* `OnSpine r P c`: `c` düğümü `r` omurgadan (`P t`, `t < r`) birinin üzerindedir.
* `sideRoot r P q`: `q`'nun hiçbir omurgada olmayan en kısa öneki (yan alt ağacın kökü);
  `q`'nun bütün önekleri omurga üzerindeyse `none`.
* `sideRoot_append`: omurga dışındaki bir `c`'nin altındaki her konumun kökü `c`'nin köküdür.
* `sideBox`: bir değişkenin kutuları, etiketli yapraklarının kökleri.
* `sideBox_card_le`, `sideBox_mem_card_le`: her değişken ≤ r kutuda, her kutuda ≤ r seçilmiş
  değişken (`none` kutusu dahil: bir omurga üzerinde en çok bir yaprak vardır).
* `side_subtree_leaves_inter_card_le`: kutu paylaşmayan `I` için, omurga dışındaki her alt
  formülün yapraklarında `I`'dan en çok bir değişken vardır;
  `side_subtree_vars_inter_card_le`: dolayısıyla polinomu en çok birine bağlıdır.
* `side_subtree_select`: omurga seçimi + çatışmasız seçim birlikte;
  `|X| ≤ towerE r ((r·r + 1)·|I|)`.
* `leafEnum`, `leafEnum_mem`, `leafEnum_cover`: read-k formülde yaprak sıralaması (`r = k`);
  `side_subtree_select_readK` varsayımsız read-k biçimidir.
-/

namespace NexusPit

namespace Formula

section SideRoot

/-- `c` düğümü `r` omurgadan birinin üzerindedir. -/
def OnSpine (r : ℕ) (P : ℕ → List Bool) (c : List Bool) : Prop := ∃ t < r, c <+: P t

instance (r : ℕ) (P : ℕ → List Bool) (c : List Bool) : Decidable (OnSpine r P c) :=
  inferInstanceAs (Decidable (∃ t < r, c <+: P t))

/-- Yan alt ağaç kökü: `q`'nun hiçbir omurgada olmayan en kısa öneki. -/
def sideRoot (r : ℕ) (P : ℕ → List Bool) (q : List Bool) : Option (List Bool) :=
  q.inits.find? (fun c => decide (¬ OnSpine r P c))

theorem sideRoot_isSome {r : ℕ} {P : ℕ → List Bool} {c : List Bool} (hc : ¬ OnSpine r P c) :
    (sideRoot r P c).isSome := by
  unfold sideRoot
  rw [List.find?_isSome]
  exact ⟨c, (List.mem_inits c c).mpr (List.prefix_refl c), decide_eq_true hc⟩

/-- **Anahtar lemma.** Omurga dışındaki `c`'nin altındaki her konumun kökü `c`'nin köküdür. -/
theorem sideRoot_append {r : ℕ} {P : ℕ → List Bool} {c : List Bool} (hc : ¬ OnSpine r P c)
    (t : List Bool) : sideRoot r P (c ++ t) = sideRoot r P c := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (sideRoot_isSome hc)
  rw [hs]
  unfold sideRoot at hs ⊢
  rw [List.inits_append, List.find?_append, hs, Option.some_or]

theorem sideRoot_eq_some {r : ℕ} {P : ℕ → List Bool} {q s : List Bool}
    (h : sideRoot r P q = some s) : s <+: q ∧ ¬ OnSpine r P s := by
  unfold sideRoot at h
  have h2 := List.find?_some h
  beta_reduce at h2
  exact ⟨(List.mem_inits s q).mp (List.mem_of_find?_eq_some h), of_decide_eq_true h2⟩

theorem sideRoot_eq_none {r : ℕ} {P : ℕ → List Bool} {q : List Bool}
    (h : sideRoot r P q = none) : OnSpine r P q := by
  unfold sideRoot at h
  rw [List.find?_eq_none] at h
  have hq := h q ((List.mem_inits q q).mpr (List.prefix_refl q))
  by_contra hn
  exact hq (decide_eq_true hn)

/-- Bir değişkenin kutuları: etiketli yapraklarının yan alt ağaç kökleri. -/
def sideBox (r : ℕ) (P : ℕ → List Bool) (pos : ℕ → ℕ → List Bool) (x : ℕ) :
    Finset (Option (List Bool)) :=
  (Finset.range r).image (fun t => sideRoot r P (pos t x))

/-- Her değişken en çok `r` kutudadır. -/
theorem sideBox_card_le (r : ℕ) (P : ℕ → List Bool) (pos : ℕ → ℕ → List Bool) (x : ℕ) :
    (sideBox r P pos x).card ≤ r := by
  unfold sideBox
  exact Finset.card_image_le.trans (Finset.card_range r).le

/-- **Her kutuda en çok `r` seçilmiş değişken.** `some s` kutusu için yan alt ağaç sınırı,
`none` kutusu için yaprak konumlarının öneksizliği kullanılır. -/
theorem sideBox_mem_card_le {K : Type*} (F : Formula K) (r : ℕ) (X' : Finset ℕ)
    (pos : ℕ → ℕ → List Bool) (P : ℕ → List Bool)
    (hpos : ∀ t < r, ∀ x ∈ X', (pos t x, x) ∈ F.leafList)
    (hinj : ∀ t < r, Set.InjOn (fun x => lcp (pos t x) (P t)) X')
    (b : Option (List Bool)) :
    (X'.filter (fun x => b ∈ sideBox r P pos x)).card ≤ r := by
  classical
  cases b with
  | some s =>
    by_cases hs : OnSpine r P s
    · have hempty : X'.filter (fun x => some s ∈ sideBox r P pos x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        simp only [sideBox, Finset.mem_image, Finset.mem_range] at hx
        obtain ⟨t, _, ht⟩ := hx
        exact (sideRoot_eq_some ht).2 hs
      rw [hempty]
      exact Nat.zero_le _
    · have hc : ∀ t < r, ¬ s <+: P t := fun t ht h => hs ⟨t, ht, h⟩
      refine le_trans (Finset.card_le_card ?_) (side_subtree_vars_card_le r X' pos P hinj s hc)
      intro x hx
      simp only [Finset.mem_filter, sideBox, Finset.mem_image, Finset.mem_range] at hx ⊢
      obtain ⟨hxX, t, ht, hts⟩ := hx
      exact ⟨hxX, t, ht, (sideRoot_eq_some hts).1⟩
  | none =>
    have hsub : X'.filter (fun x => none ∈ sideBox r P pos x) ⊆
        (Finset.range r).biUnion (fun t' => X'.filter (fun x => ∃ t < r, pos t x <+: P t')) := by
      intro x hx
      simp only [Finset.mem_filter, sideBox, Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨hxX, t, ht, htn⟩ := hx
      obtain ⟨t', ht', hpre⟩ := sideRoot_eq_none htn
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨t', ht', hxX, t, ht, hpre⟩
    have hone : ∀ t' ∈ Finset.range r,
        (X'.filter (fun x => ∃ t < r, pos t x <+: P t')).card ≤ 1 := by
      intro t' _
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_filter] at hx hy
      obtain ⟨hxX, t, ht, hxp⟩ := hx
      obtain ⟨hyX, u, hu, hyp⟩ := hy
      rcases List.prefix_or_prefix_of_prefix hxp hyp with h | h
      · exact (F.leafList_prefix _ _ x y (hpos t ht x hxX) (hpos u hu y hyX) h).2
      · exact (F.leafList_prefix _ _ y x (hpos u hu y hyX) (hpos t ht x hxX) h).2.symm
    calc (X'.filter (fun x => none ∈ sideBox r P pos x)).card
        ≤ ((Finset.range r).biUnion
            (fun t' => X'.filter (fun x => ∃ t < r, pos t x <+: P t'))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range r).card * 1 := Finset.card_biUnion_le_card_mul _ _ _ hone
      _ = r := by simp

/-- `x`'in yaprak konumları, formüldeki sırayla. -/
def leafPos {K : Type*} (F : Formula K) (x : ℕ) : List (List Bool) :=
  (F.leafList.filter (fun u => decide (u.2 = x))).map Prod.fst

theorem mem_leafPos {K : Type*} {F : Formula K} {x : ℕ} {q : List Bool} :
    q ∈ F.leafPos x ↔ (q, x) ∈ F.leafList := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp h
    rw [List.mem_filter] at hab
    have hb : b = x := of_decide_eq_true hab.2
    subst hb
    exact hab.1
  · intro h
    exact List.mem_map.mpr ⟨(q, x), List.mem_filter.mpr ⟨h, decide_eq_true rfl⟩, rfl⟩

theorem length_leafPos {K : Type*} (F : Formula K) (x : ℕ) :
    (F.leafPos x).length = F.reads x := by
  rw [leafPos, List.length_map, ← List.countP_eq_length_filter, ← reads_eq_countP]

/-- `x`'in `t`'inci yaprağının konumu; yapraklar bitince ilk yaprak tekrarlanır. -/
def leafEnum {K : Type*} (F : Formula K) (t x : ℕ) : List Bool :=
  (F.leafPos x).getD t ((F.leafPos x).headD [])

theorem getD_mem_of_mem {α : Type*} (l : List α) (t : ℕ) (d : α) (hd : d ∈ l) :
    l.getD t d ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[t]? with
  | none => simpa using hd
  | some v => exact List.mem_iff_getElem?.mpr ⟨t, h⟩

/-- En az bir kez okunan değişkenin her `leafEnum` konumu onun bir yaprağıdır. -/
theorem leafEnum_mem {K : Type*} (F : Formula K) (t x : ℕ) (hx : 0 < F.reads x) :
    (F.leafEnum t x, x) ∈ F.leafList := by
  rw [← mem_leafPos]
  apply getD_mem_of_mem
  have hne : F.leafPos x ≠ [] := List.ne_nil_of_length_pos (by rw [length_leafPos]; exact hx)
  cases hL : F.leafPos x with
  | nil => exact absurd hL hne
  | cons a l => simp

/-- Read-k formülde `leafEnum t x` (`t < k`) değişkenin bütün yapraklarını kapsar. -/
theorem leafEnum_cover {K : Type*} (F : Formula K) (k : ℕ) (hF : F.ReadK k) (x : ℕ)
    (q : List Bool) (hq : (q, x) ∈ F.leafList) : ∃ t < k, F.leafEnum t x = q := by
  obtain ⟨i, hi, hiq⟩ := List.mem_iff_getElem.mp (mem_leafPos.mpr hq)
  refine ⟨i, lt_of_lt_of_le hi ((length_leafPos F x).trans_le (hF x)), ?_⟩
  rw [leafEnum, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hiq]

/-- **Yan alt ağaçta en çok bir seçilmiş değişkenin yaprağı.** `pos t x` (`t < r`), `I`'daki
her değişkenin bütün yapraklarını kapsasın ve `I` kutu paylaşmasın. Hiçbir omurgada olmayan bir
`c` konumundaki alt formülün yapraklarında `I`'dan en çok bir değişken bulunur. -/
theorem side_subtree_leaves_inter_card_le {K : Type*} (F : Formula K) (r : ℕ)
    (P : ℕ → List Bool) (pos : ℕ → ℕ → List Bool) (I : Finset ℕ)
    (hcover : ∀ x ∈ I, ∀ q, (q, x) ∈ F.leafList → ∃ t < r, pos t x = q)
    (hI : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ SharesBox (sideBox r P pos) u v)
    (c : List Bool) (hc : ¬ OnSpine r P c) (G : Formula K) (hG : F.subAt c = some G) :
    ((G.leafList.map Prod.snd).toFinset ∩ I).card ≤ 1 := by
  classical
  have key : ∀ x ∈ (G.leafList.map Prod.snd).toFinset ∩ I,
      sideRoot r P c ∈ sideBox r P pos x := by
    intro x hx
    rw [Finset.mem_inter] at hx
    have h1 := hx.1
    simp only [List.mem_toFinset, List.mem_map] at h1
    obtain ⟨⟨q, x'⟩, hq, hx'⟩ := h1
    simp only at hx'
    subst hx'
    have hF := (mem_leafList_subAt c F G hG q x').mp hq
    obtain ⟨t, ht, hpt⟩ := hcover x' hx.2 (c ++ q) hF
    simp only [sideBox, Finset.mem_image, Finset.mem_range]
    exact ⟨t, ht, by rw [hpt, sideRoot_append hc]⟩
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  exact hI x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 hxy
    ⟨sideRoot r P c, key x hx, key y hy⟩

end SideRoot

section SideVars

variable {K : Type*} [Field K]

/-- **Yan alt ağaç en çok bir seçilmiş değişkene bağlıdır.** `pos t x` (`t < r`), `I`'daki her
değişkenin bütün yapraklarını kapsasın ve `I` kutu paylaşmasın. O zaman hiçbir omurgada olmayan
bir `c` konumundaki alt formülün polinomu `I`'dan en çok bir değişkene bağlıdır. -/
theorem side_subtree_vars_inter_card_le (F : Formula K) (r : ℕ) (P : ℕ → List Bool)
    (pos : ℕ → ℕ → List Bool) (I : Finset ℕ)
    (hcover : ∀ x ∈ I, ∀ q, (q, x) ∈ F.leafList → ∃ t < r, pos t x = q)
    (hI : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ SharesBox (sideBox r P pos) u v)
    (c : List Bool) (hc : ¬ OnSpine r P c) (G : Formula K) (hG : F.subAt c = some G) :
    (G.toPoly.vars ∩ I).card ≤ 1 :=
  le_trans (Finset.card_le_card (Finset.inter_subset_inter (vars_toPoly_subset G) subset_rfl))
    (side_subtree_leaves_inter_card_le F r P pos I hcover hI c hc G hG)

/-- **Madde 8, birleşik biçim.** `pos t x` (`t < r`) `X`'teki her değişkenin yapraklarını
sıralasın (her biri bir yaprak, hepsi kapsanmış). `P` omurgaları ve `I ⊆ X` vardır:
`|X| ≤ towerE r ((r·r + 1)·|I|)`, her omurgada sarkma noktaları `I` üzerinde farklıdır ve
omurga dışındaki her alt formülün yapraklarında `I`'dan en çok bir değişken vardır
(dolayısıyla polinomu en çok birine bağlıdır). -/
theorem side_subtree_select (F : Formula K) (r : ℕ) (X : Finset ℕ) (pos : ℕ → ℕ → List Bool)
    (hpos : ∀ t < r, ∀ x ∈ X, (pos t x, x) ∈ F.leafList)
    (hcover : ∀ x ∈ X, ∀ q, (q, x) ∈ F.leafList → ∃ t < r, pos t x = q) :
    ∃ P : ℕ → List Bool, ∃ I ⊆ X, X.card ≤ towerE r ((r * r + 1) * I.card) ∧
      (∀ t < r, Set.InjOn (fun x => lcp (pos t x) (P t)) I) ∧
      ∀ c, ¬ OnSpine r P c → ∀ G, F.subAt c = some G →
        ((G.leafList.map Prod.snd).toFinset ∩ I).card ≤ 1 ∧ (G.toPoly.vars ∩ I).card ≤ 1 := by
  classical
  obtain ⟨P, X', hX', hcard, hinj⟩ := F.spine_select_iter r X pos hpos
  have hpos' : ∀ t < r, ∀ x ∈ X', (pos t x, x) ∈ F.leafList :=
    fun t ht x hx => hpos t ht x (hX' hx)
  obtain ⟨I, hI, hIcard, hIind⟩ := exists_box_independent X' (sideBox r P pos) r
    (sideBox_card_le r P pos) (sideBox_mem_card_le F r X' pos P hpos' hinj)
  refine ⟨P, I, hI.trans hX', hcard.trans (towerE_mono r hIcard), ?_, ?_⟩
  · intro t ht
    exact (hinj t ht).mono (Finset.coe_subset.mpr hI)
  · intro c hc G hG
    have hcov : ∀ x ∈ I, ∀ q, (q, x) ∈ F.leafList → ∃ t < r, pos t x = q :=
      fun x hx => hcover x (hX' (hI hx))
    exact ⟨side_subtree_leaves_inter_card_le F r P pos I hcov hIind c hc G hG,
      side_subtree_vars_inter_card_le F r P pos I hcov hIind c hc G hG⟩

/-- **Madde 8, read-k formül için.** `X`'teki her değişken en az bir kez okunsun. `P`
omurgaları ve `I ⊆ X` vardır: `|X| ≤ towerE k ((k·k + 1)·|I|)`, her omurgada sarkma noktaları
`I` üzerinde farklıdır ve omurga dışındaki her alt formülün yapraklarında `I`'dan en çok bir
değişken vardır (dolayısıyla polinomu en çok birine bağlıdır). -/
theorem side_subtree_select_readK (F : Formula K) (k : ℕ) (hF : F.ReadK k) (X : Finset ℕ)
    (hX : ∀ x ∈ X, 0 < F.reads x) :
    ∃ P : ℕ → List Bool, ∃ I ⊆ X, X.card ≤ towerE k ((k * k + 1) * I.card) ∧
      (∀ t < k, Set.InjOn (fun x => lcp (F.leafEnum t x) (P t)) I) ∧
      ∀ c, ¬ OnSpine k P c → ∀ G, F.subAt c = some G →
        ((G.leafList.map Prod.snd).toFinset ∩ I).card ≤ 1 ∧ (G.toPoly.vars ∩ I).card ≤ 1 :=
  side_subtree_select F k X F.leafEnum (fun t _ x hx => F.leafEnum_mem t x (hX x hx))
    (fun x _ q hq => F.leafEnum_cover k hF x q hq)

end SideVars

end Formula

end NexusPit
