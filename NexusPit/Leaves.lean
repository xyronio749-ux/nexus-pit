import NexusPit.Formula
import NexusPit.Spine
import Mathlib.Algebra.MvPolynomial.Variables

/-!
NEXUS-PIT — NX-086 madde 7–8'in formüle bağlanması.

* `leafList`: değişken yapraklarının (konum, değişken) listesi; `reads_eq_countP`.
* `leafList_prefix`: yaprak konumları öneksizdir; aynı konum aynı değişkendir.
* `subAt`: bir konumdaki alt formül; `mem_leafList_subAt` yapraklarını, `vars_toPoly_subset`
  polinomunun değişkenlerini belirler; `subAt_mem_properSubs` kök dışındaki konumların alt
  formüllerinin `properSubs` içinde olduğunu (dolayısıyla NX hipotezine tabi olduğunu) verir.
* `spine_select`, `spine_select_iter`: omurga lemması formül düzeyinde, tek ve r etiket için.
* `side_subtree_vars_card_le`: hiçbir omurganın öneki olmayan bir alt ağaçta en çok r seçilmiş
  değişkenin yaprağı bulunur.
-/

namespace NexusPit

namespace Formula

section Leaves

variable {K : Type*}

/-- Değişken yapraklarının (konum, değişken) listesi. Konum kökten adımlar: sol `false`. -/
def leafList : Formula K → List (List Bool × ℕ)
  | leaf i _ _ => [([], i)]
  | const _ => []
  | add _ _ L R =>
      L.leafList.map (fun u => (false :: u.1, u.2)) ++ R.leafList.map (fun u => (true :: u.1, u.2))
  | mul _ _ L R =>
      L.leafList.map (fun u => (false :: u.1, u.2)) ++ R.leafList.map (fun u => (true :: u.1, u.2))

/-- Okuma sayısı, yaprak listesindeki sayımdır. -/
theorem reads_eq_countP (i : ℕ) :
    ∀ F : Formula K, F.reads i = F.leafList.countP (fun u => decide (u.2 = i))
  | leaf j a b => by
      simp only [reads, leafList, List.countP_cons, List.countP_nil]
      by_cases h : j = i <;> simp [h]
  | const c => rfl
  | add α β L R => by
      simp [reads, leafList, List.countP_append, List.countP_map, Function.comp_def,
        reads_eq_countP i L, reads_eq_countP i R]
  | mul α β L R => by
      simp [reads, leafList, List.countP_append, List.countP_map, Function.comp_def,
        reads_eq_countP i L, reads_eq_countP i R]

theorem mem_leafList_node {L R : Formula K} {p : List Bool} {i : ℕ}
    (h : (p, i) ∈ L.leafList.map (fun u => (false :: u.1, u.2)) ++
      R.leafList.map (fun u => (true :: u.1, u.2))) :
    (∃ p', p = false :: p' ∧ (p', i) ∈ L.leafList) ∨
      (∃ p', p = true :: p' ∧ (p', i) ∈ R.leafList) := by
  rw [List.mem_append, List.mem_map, List.mem_map] at h
  rcases h with ⟨⟨p', i'⟩, hm, he⟩ | ⟨⟨p', i'⟩, hm, he⟩
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Or.inl ⟨p', rfl, hm⟩
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Or.inr ⟨p', rfl, hm⟩

theorem leafList_prefix_node {L R : Formula K}
    (ihL : ∀ (p q : List Bool) (i j : ℕ), (p, i) ∈ L.leafList → (q, j) ∈ L.leafList →
      p <+: q → p = q ∧ i = j)
    (ihR : ∀ (p q : List Bool) (i j : ℕ), (p, i) ∈ R.leafList → (q, j) ∈ R.leafList →
      p <+: q → p = q ∧ i = j)
    (p q : List Bool) (i j : ℕ)
    (hp : (p, i) ∈ L.leafList.map (fun u => (false :: u.1, u.2)) ++
      R.leafList.map (fun u => (true :: u.1, u.2)))
    (hq : (q, j) ∈ L.leafList.map (fun u => (false :: u.1, u.2)) ++
      R.leafList.map (fun u => (true :: u.1, u.2)))
    (hpq : p <+: q) : p = q ∧ i = j := by
  rcases mem_leafList_node hp with ⟨p', rfl, hp'⟩ | ⟨p', rfl, hp'⟩ <;>
    rcases mem_leafList_node hq with ⟨q', rfl, hq'⟩ | ⟨q', rfl, hq'⟩ <;>
    simp only [List.cons_prefix_cons, Bool.false_eq_true, Bool.true_eq_false, false_and,
      true_and] at hpq
  · obtain ⟨h1, h2⟩ := ihL p' q' i j hp' hq' hpq
    exact ⟨by rw [h1], h2⟩
  · obtain ⟨h1, h2⟩ := ihR p' q' i j hp' hq' hpq
    exact ⟨by rw [h1], h2⟩

/-- **Yaprak konumları öneksizdir; aynı konum aynı değişkendir.** -/
theorem leafList_prefix :
    ∀ (F : Formula K) (p q : List Bool) (i j : ℕ), (p, i) ∈ F.leafList → (q, j) ∈ F.leafList →
      p <+: q → p = q ∧ i = j
  | leaf k a b, p, q, i, j, hp, hq, _ => by
      simp only [leafList, List.mem_singleton, Prod.mk.injEq] at hp hq
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨rfl, rfl⟩
  | const c, _, _, _, _, hp, _, _ => by simp [leafList] at hp
  | add α β L R, p, q, i, j, hp, hq, hpq =>
      leafList_prefix_node (leafList_prefix L) (leafList_prefix R) p q i j hp hq hpq
  | mul α β L R, p, q, i, j, hp, hq, hpq =>
      leafList_prefix_node (leafList_prefix L) (leafList_prefix R) p q i j hp hq hpq

/-- Bir konumdaki alt formül. -/
def subAt : Formula K → List Bool → Option (Formula K)
  | F, [] => some F
  | add _ _ L R, b :: p => if b then R.subAt p else L.subAt p
  | mul _ _ L R, b :: p => if b then R.subAt p else L.subAt p
  | leaf _ _ _, _ :: _ => none
  | const _, _ :: _ => none

/-- Bir konumdaki alt formülün yaprakları: `(q, i)` onda ⇔ `(c ++ q, i)` formülde. -/
theorem mem_leafList_subAt :
    ∀ (c : List Bool) (F G : Formula K), F.subAt c = some G →
      ∀ (q : List Bool) (i : ℕ), (q, i) ∈ G.leafList ↔ (c ++ q, i) ∈ F.leafList
  | [], F, G, h, q, i => by
      simp only [subAt, Option.some.injEq] at h
      subst h
      simp
  | b :: c, F, G, h, q, i => by
      cases F with
      | leaf k a b' => simp [subAt] at h
      | const c' => simp [subAt] at h
      | add α β L R =>
        cases b
        · simp only [subAt, Bool.false_eq_true, ite_false] at h
          rw [mem_leafList_subAt c L G h q i]
          simp [leafList, List.cons_append]
        · simp only [subAt, ite_true] at h
          rw [mem_leafList_subAt c R G h q i]
          simp [leafList, List.cons_append]
      | mul α β L R =>
        cases b
        · simp only [subAt, Bool.false_eq_true, ite_false] at h
          rw [mem_leafList_subAt c L G h q i]
          simp [leafList, List.cons_append]
        · simp only [subAt, ite_true] at h
          rw [mem_leafList_subAt c R G h q i]
          simp [leafList, List.cons_append]

theorem mem_subs_self (F : Formula K) : F ∈ F.subs := by
  cases F <;> simp [subs]

theorem subs_subset_of_mem_subs :
    ∀ {F G : Formula K}, G ∈ F.subs → G.subs ⊆ F.subs
  | leaf i a b, G, h => by
      simp only [subs, List.mem_singleton] at h
      subst h
      exact List.Subset.refl _
  | const c, G, h => by
      simp only [subs, List.mem_singleton] at h
      subst h
      exact List.Subset.refl _
  | add α β L R, G, h => by
      simp only [subs, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact List.Subset.refl _
      · exact fun x hx => by
          simp only [subs, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl (subs_subset_of_mem_subs h hx))
      · exact fun x hx => by
          simp only [subs, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (subs_subset_of_mem_subs h hx))
  | mul α β L R, G, h => by
      simp only [subs, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact List.Subset.refl _
      · exact fun x hx => by
          simp only [subs, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl (subs_subset_of_mem_subs h hx))
      · exact fun x hx => by
          simp only [subs, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (subs_subset_of_mem_subs h hx))

theorem subAt_mem_subs : ∀ (c : List Bool) (F G : Formula K), F.subAt c = some G → G ∈ F.subs
  | [], F, G, h => by
      simp only [subAt, Option.some.injEq] at h
      subst h
      exact mem_subs_self F
  | b :: c, F, G, h => by
      cases F with
      | leaf k a b' => simp [subAt] at h
      | const c' => simp [subAt] at h
      | add α β L R =>
        cases b
        · simp only [subAt, Bool.false_eq_true, ite_false] at h
          simp only [subs, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl (subAt_mem_subs c L G h))
        · simp only [subAt, ite_true] at h
          simp only [subs, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (subAt_mem_subs c R G h))
      | mul α β L R =>
        cases b
        · simp only [subAt, Bool.false_eq_true, ite_false] at h
          simp only [subs, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl (subAt_mem_subs c L G h))
        · simp only [subAt, ite_true] at h
          simp only [subs, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (subAt_mem_subs c R G h))

/-- Kök dışındaki bir konumdaki alt formül `properSubs` içindedir (NX hipotezine tabidir). -/
theorem subAt_mem_properSubs (b : Bool) (c : List Bool) (F G : Formula K)
    (h : F.subAt (b :: c) = some G) : G ∈ F.properSubs := by
  cases F with
  | leaf k a b' => simp [subAt] at h
  | const c' => simp [subAt] at h
  | add α β L R =>
    cases b
    · simp only [subAt, Bool.false_eq_true, ite_false] at h
      simp only [properSubs, List.mem_append]
      exact Or.inl (subAt_mem_subs c L G h)
    · simp only [subAt, ite_true] at h
      simp only [properSubs, List.mem_append]
      exact Or.inr (subAt_mem_subs c R G h)
  | mul α β L R =>
    cases b
    · simp only [subAt, Bool.false_eq_true, ite_false] at h
      simp only [properSubs, List.mem_append]
      exact Or.inl (subAt_mem_subs c L G h)
    · simp only [subAt, ite_true] at h
      simp only [properSubs, List.mem_append]
      exact Or.inr (subAt_mem_subs c R G h)

end Leaves

section Vars

variable {K : Type*} [Field K]

open MvPolynomial

/-- **Bir formülün polinomu yalnız yapraklarındaki değişkenlere bağlıdır.** -/
theorem vars_toPoly_subset :
    ∀ F : Formula K, F.toPoly.vars ⊆ (F.leafList.map Prod.snd).toFinset
  | leaf i a b => by
      classical
      intro v hv
      simp only [toPoly] at hv
      have h1 := vars_add_subset (C a * X i) (C b) hv
      rw [Finset.mem_union, vars_C] at h1
      rcases h1 with h1 | h1
      · have h2 := vars_mul (C a) (X i) h1
        rw [Finset.mem_union, vars_C, vars_X] at h2
        simp only [Finset.notMem_empty, false_or, Finset.mem_singleton] at h2
        simp [leafList, h2]
      · simp at h1
  | const c => by simp [toPoly, vars_C]
  | add α β L R => by
      classical
      intro v hv
      simp only [toPoly] at hv
      have h1 := vars_add_subset _ _ hv
      rw [Finset.mem_union, vars_C] at h1
      rcases h1 with h1 | h1
      · have h2 := vars_mul _ _ h1
        rw [Finset.mem_union, vars_C] at h2
        rcases h2 with h2 | h2
        · simp at h2
        · have h3 := vars_add_subset _ _ h2
          rw [Finset.mem_union] at h3
          rcases h3 with h3 | h3
          · have := vars_toPoly_subset L h3
            simp only [List.mem_toFinset, List.mem_map] at this ⊢
            obtain ⟨u, hu, rfl⟩ := this
            exact ⟨(false :: u.1, u.2),
              List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨u, hu, rfl⟩)), rfl⟩
          · have := vars_toPoly_subset R h3
            simp only [List.mem_toFinset, List.mem_map] at this ⊢
            obtain ⟨u, hu, rfl⟩ := this
            exact ⟨(true :: u.1, u.2),
              List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨u, hu, rfl⟩)), rfl⟩
      · simp at h1
  | mul α β L R => by
      classical
      intro v hv
      simp only [toPoly] at hv
      have h1 := vars_add_subset _ _ hv
      rw [Finset.mem_union, vars_C] at h1
      rcases h1 with h1 | h1
      · have h2 := vars_mul _ _ h1
        rw [Finset.mem_union, vars_C] at h2
        rcases h2 with h2 | h2
        · simp at h2
        · have h3 := vars_mul _ _ h2
          rw [Finset.mem_union] at h3
          rcases h3 with h3 | h3
          · have := vars_toPoly_subset L h3
            simp only [List.mem_toFinset, List.mem_map] at this ⊢
            obtain ⟨u, hu, rfl⟩ := this
            exact ⟨(false :: u.1, u.2),
              List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨u, hu, rfl⟩)), rfl⟩
          · have := vars_toPoly_subset R h3
            simp only [List.mem_toFinset, List.mem_map] at this ⊢
            obtain ⟨u, hu, rfl⟩ := this
            exact ⟨(true :: u.1, u.2),
              List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨u, hu, rfl⟩)), rfl⟩
      · simp at h1

end Vars

section SpineFormula

variable {K : Type*}

/-- **Omurga lemması, formül düzeyinde (tek etiket).** `pos x`, `x`'in bir yaprağının konumu
olsun. Bir `P` yolu ve `X' ⊆ X` vardır: `|X| ≤ 2^|X'|` ve sarkma noktaları `X'` üzerinde
birbirinden farklı. -/
theorem spine_select (F : Formula K) (X : Finset ℕ) (pos : ℕ → List Bool)
    (hpos : ∀ x ∈ X, (pos x, x) ∈ F.leafList) :
    ∃ P : List Bool, ∃ X' ⊆ X, X.card ≤ 2 ^ X'.card ∧
      Set.InjOn (fun x => lcp (pos x) P) X' := by
  classical
  have hinjX : Set.InjOn pos X := by
    intro x hx y hy hxy
    have := F.leafList_prefix (pos x) (pos y) x y (hpos x hx) (hpos y hy) (by rw [hxy])
    exact this.2
  set S := X.image pos with hS
  have hpf : PrefixFree S := by
    intro u hu v hv huv
    simp only [hS, Finset.mem_image] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    exact (F.leafList_prefix (pos x) (pos y) x y (hpos x hx) (hpos y hy) huv).1
  obtain ⟨P, T, hT, hcard, hinj⟩ :=
    heavy_path (S.sup List.length) S (fun w hw => Finset.le_sup (f := List.length) hw) hpf
  set X' := X.filter (fun x => pos x ∈ T) with hX'
  have hX'sub : X' ⊆ X := Finset.filter_subset _ _
  have himg : X'.image pos = T := by
    ext w
    simp only [hX', Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxT⟩, rfl⟩
      exact hxT
    · intro hw
      have hwS := hT hw
      simp only [hS, Finset.mem_image] at hwS
      obtain ⟨x, hx, rfl⟩ := hwS
      exact ⟨x, ⟨hx, hw⟩, rfl⟩
  have hcardX' : X'.card = T.card := by
    rw [← himg, Finset.card_image_of_injOn (hinjX.mono (by exact_mod_cast hX'sub))]
  have hcardX : X.card = S.card := (Finset.card_image_of_injOn hinjX).symm
  refine ⟨P, X', hX'sub, ?_, ?_⟩
  · rw [hcardX, hcardX']
    exact hcard
  · intro x hx y hy hxy
    have hxT : pos x ∈ T := (Finset.mem_filter.mp hx).2
    have hyT : pos y ∈ T := (Finset.mem_filter.mp hy).2
    have := hinj hxT hyT hxy
    exact hinjX (hX'sub hx) (hX'sub hy) this

/-- Kule: `towerE 0 n = n`, `towerE (r+1) n = 2 ^ towerE r n`. -/
def towerE : ℕ → ℕ → ℕ
  | 0, n => n
  | r + 1, n => 2 ^ towerE r n

theorem towerE_mono (r : ℕ) {a b : ℕ} (h : a ≤ b) : towerE r a ≤ towerE r b := by
  induction r with
  | zero => exact h
  | succ r ih => exact Nat.pow_le_pow_right (by norm_num) ih

/-- **Omurga lemması, r etiket.** Her `t < r` için `pos t x`, `x`'in bir yaprağının konumu.
`P` yolları ve `X' ⊆ X` vardır: `|X| ≤ towerE r |X'|` ve her `t` için sarkma noktaları
`X'` üzerinde birbirinden farklı. -/
theorem spine_select_iter (F : Formula K) :
    ∀ (r : ℕ) (X : Finset ℕ) (pos : ℕ → ℕ → List Bool),
      (∀ t < r, ∀ x ∈ X, (pos t x, x) ∈ F.leafList) →
      ∃ P : ℕ → List Bool, ∃ X' ⊆ X, X.card ≤ towerE r X'.card ∧
        ∀ t < r, Set.InjOn (fun x => lcp (pos t x) (P t)) X' := by
  intro r
  induction r with
  | zero =>
    intro X pos _
    exact ⟨fun _ => [], X, subset_rfl, le_rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | succ r ih =>
    intro X pos hpos
    obtain ⟨P0, X1, hX1, hc1, hinj0⟩ :=
      spine_select F X (pos 0) (hpos 0 (Nat.succ_pos r))
    obtain ⟨P', X', hX', hc', hinj'⟩ := ih X1 (fun t => pos (t + 1))
      (fun t ht x hx => hpos (t + 1) (by omega) x (hX1 hx))
    refine ⟨fun t => if t = 0 then P0 else P' (t - 1), X', hX'.trans hX1, ?_, ?_⟩
    · calc X.card ≤ 2 ^ X1.card := hc1
        _ ≤ 2 ^ towerE r X'.card := Nat.pow_le_pow_right (by norm_num) hc'
        _ = towerE (r + 1) X'.card := rfl
    · intro t ht
      by_cases h0 : t = 0
      · subst h0
        simp only [ite_true]
        exact hinj0.mono (by exact_mod_cast hX')
      · have := hinj' (t - 1) (by omega)
        have ht' : t - 1 + 1 = t := by omega
        simp only [ht'] at this
        simpa [h0] using this

/-- **Yan alt ağaç, formül düzeyinde.** Seçilmiş `X'` ve omurgalar için, hiçbir `P t`'nin
öneki olmayan bir `c` konumunun altında etiketli yaprağı bulunan değişken sayısı ≤ r. -/
theorem side_subtree_vars_card_le (r : ℕ) (X' : Finset ℕ) (pos : ℕ → ℕ → List Bool)
    (P : ℕ → List Bool) (hinj : ∀ t < r, Set.InjOn (fun x => lcp (pos t x) (P t)) X')
    (c : List Bool) (hc : ∀ t < r, ¬ c <+: P t) :
    (X'.filter (fun x => ∃ t < r, c <+: pos t x)).card ≤ r := by
  classical
  have hsub : X'.filter (fun x => ∃ t < r, c <+: pos t x) ⊆
      (Finset.range r).biUnion (fun t => X'.filter (fun x => c <+: pos t x)) := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨hxX, t, ht, hct⟩ := hx
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨t, ht, hxX, hct⟩
  have hone : ∀ t ∈ Finset.range r, (X'.filter (fun x => c <+: pos t x)).card ≤ 1 := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter] at hx hy
    have hx' := lcp_eq_of_prefix c (pos t x) (P t) hx.2 (hc t ht)
    have hy' := lcp_eq_of_prefix c (pos t y) (P t) hy.2 (hc t ht)
    exact hinj t ht hx.1 hy.1 (by simp only [hx', hy'])
  calc (X'.filter (fun x => ∃ t < r, c <+: pos t x)).card
      ≤ ((Finset.range r).biUnion (fun t => X'.filter (fun x => c <+: pos t x))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range r).card * 1 := Finset.card_biUnion_le_card_mul _ _ _ hone
    _ = r := by simp

end SpineFormula

end Formula

end NexusPit
