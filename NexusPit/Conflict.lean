import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import NexusPit.Spine

/-!
NEXUS-PIT — NX-086 madde 8: yan alt ağaçların çatışma grafiği.

Her değişkenin okumaları en çok `r` "kutuya" (yan alt ağaca) düşer ve her kutu en çok
`r` değişkenin okumasını içerir. İki değişken ortak bir kutuyu paylaşıyorsa çatışır.

* `exists_independent`: simetrik ve derecesi ≤ Δ olan bir ilişkide `|V| ≤ (Δ + 1)·|I|`
  olan bağımsız bir `I` vardır (açgözlü seçim).
* `conflict_degree_le`: çatışma derecesi ≤ r·r.
* `exists_box_independent`: hiçbir kutuyu paylaşmayan `I` ile `|V| ≤ (r·r + 1)·|I|`.

Not: NX-083'te derece r(r − 1) ile sınırlanmıştı (değişkenin kendisi sayılmadan); burada
kendisi de sayıldığı için r·r kullanıldı. Bu, N(k) sınırını yalnız sabit bir çarpanla
değiştirir.
-/

namespace NexusPit

/-- **Açgözlü bağımsız küme.** -/
theorem exists_independent {α : Type*} (adj : α → α → Prop) [DecidableRel adj]
    (hsymm : ∀ u v, adj u v → adj v u) (Δ : ℕ) :
    ∀ (n : ℕ) (V : Finset α), V.card ≤ n → (∀ v ∈ V, (V.filter (adj v)).card ≤ Δ) →
      ∃ I ⊆ V, V.card ≤ (Δ + 1) * I.card ∧ ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ adj u v := by
  classical
  intro n
  induction n with
  | zero =>
    intro V hV _
    refine ⟨∅, Finset.empty_subset _, ?_, by simp⟩
    rw [Nat.le_zero.mp hV]
    exact Nat.zero_le _
  | succ n ih =>
    intro V hV hdeg
    rcases V.eq_empty_or_nonempty with hVe | ⟨v, hv⟩
    · refine ⟨∅, Finset.empty_subset _, ?_, by simp⟩
      rw [hVe]
      exact Nat.zero_le _
    · set V' := (V.erase v).filter (fun u => ¬ adj v u) with hV'
      have hV'sub : V' ⊆ V := fun u hu =>
        Finset.mem_of_mem_erase (Finset.mem_filter.mp hu).1
      have hvV' : v ∉ V' := fun h => by
        simp [hV'] at h
      have hV'card : V'.card ≤ n := by
        have h1 : V'.card ≤ (V.erase v).card := Finset.card_filter_le _ _
        have h2 : (V.erase v).card = V.card - 1 := Finset.card_erase_of_mem hv
        have h3 : 0 < V.card := Finset.card_pos.mpr ⟨v, hv⟩
        omega
      have hdeg' : ∀ u ∈ V', (V'.filter (adj u)).card ≤ Δ := by
        intro u hu
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hV'sub))
          (hdeg u (hV'sub hu))
      obtain ⟨I', hI'sub, hI'card, hI'ind⟩ := ih V' hV'card hdeg'
      have hvI' : v ∉ I' := fun h => hvV' (hI'sub h)
      refine ⟨insert v I', Finset.insert_subset hv (hI'sub.trans hV'sub), ?_, ?_⟩
      · have hcover : V ⊆ insert v (V' ∪ V.filter (adj v)) := by
          intro u hu
          by_cases huv : u = v
          · simp [huv]
          · by_cases ha : adj v u
            · simp [ha, hu]
            · simp [hV', hu, huv, ha]
        have hle : V.card ≤ V'.card + (V.filter (adj v)).card + 1 := by
          calc V.card ≤ (insert v (V' ∪ V.filter (adj v))).card := Finset.card_le_card hcover
            _ ≤ (V' ∪ V.filter (adj v)).card + 1 := Finset.card_insert_le _ _
            _ ≤ V'.card + (V.filter (adj v)).card + 1 :=
                Nat.add_le_add_right (Finset.card_union_le _ _) 1
        rw [Finset.card_insert_of_notMem hvI', Nat.mul_succ]
        have := hdeg v hv
        omega
      · intro x hx y hy hxy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · have hyV' := hI'sub hy
          simp only [hV', Finset.mem_filter] at hyV'
          exact hyV'.2
        · have hxV' := hI'sub hx
          simp only [hV', Finset.mem_filter] at hxV'
          exact fun h => hxV'.2 (hsymm _ _ h)
        · exact hI'ind x hx y hy hxy

/-- Kutu paylaşımı: `u` ile `v`'nin okumaları ortak bir yan alt ağaçta. -/
def SharesBox {α β : Type*} (box : α → Finset β) (u v : α) : Prop := ∃ b ∈ box u, b ∈ box v

/-- **Çatışma derecesi ≤ r · r.** -/
theorem conflict_degree_le {α β : Type*} [DecidableEq β]
    (V : Finset α) (box : α → Finset β) (r : ℕ)
    (hbox : ∀ v, (box v).card ≤ r) (hmem : ∀ b, (V.filter (fun u => b ∈ box u)).card ≤ r)
    [DecidableRel (SharesBox box)] (v : α) :
    (V.filter (SharesBox box v)).card ≤ r * r := by
  classical
  have hsub : V.filter (SharesBox box v) ⊆
      (box v).biUnion (fun b => V.filter (fun u => b ∈ box u)) := by
    intro u hu
    simp only [Finset.mem_filter, SharesBox] at hu
    obtain ⟨huV, b, hb, hbu⟩ := hu
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨b, hb, huV, hbu⟩
  calc (V.filter (SharesBox box v)).card
      ≤ ((box v).biUnion (fun b => V.filter (fun u => b ∈ box u))).card :=
        Finset.card_le_card hsub
    _ ≤ (box v).card * r := Finset.card_biUnion_le_card_mul _ _ _ (fun b _ => hmem b)
    _ ≤ r * r := Nat.mul_le_mul_right r (hbox v)

/-- **Çatışmasız büyük alt küme.** Hiçbir kutuyu paylaşmayan `I ⊆ V`, `|V| ≤ (r·r+1)·|I|`. -/
theorem exists_box_independent {α β : Type*} [DecidableEq β]
    (V : Finset α) (box : α → Finset β) (r : ℕ)
    (hbox : ∀ v, (box v).card ≤ r) (hmem : ∀ b, (V.filter (fun u => b ∈ box u)).card ≤ r) :
    ∃ I ⊆ V, V.card ≤ (r * r + 1) * I.card ∧
      ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ SharesBox box u v := by
  classical
  have hsymm : ∀ u v, SharesBox box u v → SharesBox box v u := by
    rintro u v ⟨b, hbu, hbv⟩
    exact ⟨b, hbv, hbu⟩
  refine exists_independent (SharesBox box) hsymm (r * r) V.card V le_rfl ?_
  intro v _
  exact conflict_degree_le V box r hbox hmem v

/-- **Omurgaların birleşimi için yan alt ağaç sınırı.** `r` yolun (`P t`) her biri için
sarkma noktaları farklı `T t` seçilmiş olsun. Hiçbir yolun öneki olmayan bir `c` düğümünün
altında, bütün etiketler birlikte en çok `r` seçilmiş yaprak vardır. -/
theorem side_subtree_total_le {r : ℕ} (P : Fin r → List Bool) (T : Fin r → Finset (List Bool))
    (hinj : ∀ t, Set.InjOn (fun q => lcp q (P t)) (T t)) (c : List Bool)
    (hc : ∀ t, ¬ c <+: P t) :
    ((Finset.univ : Finset (Fin r)).biUnion (fun t => (T t).filter (fun q => c <+: q))).card
      ≤ r := by
  calc ((Finset.univ : Finset (Fin r)).biUnion (fun t => (T t).filter (fun q => c <+: q))).card
      ≤ (Finset.univ : Finset (Fin r)).card * 1 :=
        Finset.card_biUnion_le_card_mul _ _ _
          (fun t _ => side_subtree_card_le_one (hinj t) (hc t))
    _ = r := by simp

end NexusPit
