import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Function

/-!
NEXUS-PIT — NX-086 madde 7: omurga (ağır yol) ve yan alt ağaç lemması.

Ağacın bir düğümü kökten başlayan adımların listesiyle (`List Bool`, `false` = sol,
`true` = sağ) gösterilir. Bir `q` yaprağının `P` kök-yaprak yolundan sarktığı nokta
`lcp q P`'dir (en uzun ortak önek).

* `lcp_eq_of_prefix`: `c`, `P`'nin öneki değilse (yani `c` yolun dışındaysa) ve `q` `c`'nin
  altındaysa `q`'nun sarkma noktası `c`'ninkiyle aynıdır.
* `side_subtree_card_le_one`: sarkma noktaları birbirinden farklı yapraklar arasından
  yolun dışındaki herhangi bir alt ağaçta en çok bir tane bulunur (NX-083 AC adım 4).
* `heavy_path`: öneksiz (hiçbiri ötekinin öneki olmayan) N konum içinden, bir `P` yolu
  için sarkma noktaları birbirinden farklı `T` alt kümesi seçilebilir ve `N ≤ 2^|T|`,
  yani `|T| ≥ log₂ N` (NX-083 AC adım 2; yol ucu dahil).
-/

namespace NexusPit

/-- En uzun ortak önek. -/
def lcp : List Bool → List Bool → List Bool
  | a :: as, b :: bs => if a = b then a :: lcp as bs else []
  | _, _ => []

@[simp] theorem lcp_nil_left (P : List Bool) : lcp [] P = [] := by cases P <;> rfl

@[simp] theorem lcp_nil_right (q : List Bool) : lcp q [] = [] := by cases q <;> rfl

theorem lcp_cons_cons (a b : Bool) (as bs : List Bool) :
    lcp (a :: as) (b :: bs) = if a = b then a :: lcp as bs else [] := rfl

/-- **Yan alt ağaç lemması (kelime biçimi).** -/
theorem lcp_eq_of_prefix : ∀ (c q P : List Bool), c <+: q → ¬ c <+: P → lcp q P = lcp c P
  | [], _, _, _, h => absurd List.nil_prefix h
  | a :: c, q, P, hq, hP => by
    obtain ⟨t, rfl⟩ := hq
    cases P with
    | nil => simp
    | cons b P' =>
      by_cases hab : a = b
      · subst hab
        have hP' : ¬ c <+: P' := fun h => hP (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        have := lcp_eq_of_prefix c (c ++ t) P' (List.prefix_append c t) hP'
        simp [List.cons_append, lcp_cons_cons, this]
      · simp [List.cons_append, lcp_cons_cons, hab]

/-- Sarkma noktaları farklı yapraklardan `P` dışındaki bir `c` alt ağacına en çok biri düşer. -/
theorem side_subtree_unique {P c q₁ q₂ : List Bool} {T : Set (List Bool)}
    (hinj : Set.InjOn (fun q => lcp q P) T) (h₁ : q₁ ∈ T) (h₂ : q₂ ∈ T)
    (hc : ¬ c <+: P) (hc₁ : c <+: q₁) (hc₂ : c <+: q₂) : q₁ = q₂ :=
  hinj h₁ h₂ (by simp only [lcp_eq_of_prefix c q₁ P hc₁ hc, lcp_eq_of_prefix c q₂ P hc₂ hc])

theorem side_subtree_card_le_one {P c : List Bool} {T : Finset (List Bool)}
    (hinj : Set.InjOn (fun q => lcp q P) T) (hc : ¬ c <+: P) :
    (T.filter (fun q => c <+: q)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  exact side_subtree_unique hinj ha.1 hb.1 hc ha.2 hb.2

/-! ### Ağır yol -/

/-- Öneksiz küme: hiçbir eleman başka bir elemanın öz öneki değil. -/
def PrefixFree (S : Finset (List Bool)) : Prop := ∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v

/-- `b` ile başlayan kelimelerin kuyrukları. -/
def tails (S : Finset (List Bool)) (b : Bool) : Finset (List Bool) :=
  (S.filter (fun w => w.head? = some b)).image List.tail

theorem mem_tails {S : Finset (List Bool)} {b : Bool} {w : List Bool} :
    w ∈ tails S b ↔ b :: w ∈ S := by
  constructor
  · intro h
    simp only [tails, Finset.mem_image, Finset.mem_filter] at h
    obtain ⟨v, ⟨hv, hhead⟩, rfl⟩ := h
    cases v with
    | nil => simp at hhead
    | cons c v' =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simpa using hv
  · intro h
    simp only [tails, Finset.mem_image, Finset.mem_filter]
    exact ⟨b :: w, ⟨h, rfl⟩, rfl⟩

theorem tails_prefixFree {S : Finset (List Bool)} (h : PrefixFree S) (b : Bool) :
    PrefixFree (tails S b) := by
  intro u hu v hv huv
  have := h _ (mem_tails.mp hu) _ (mem_tails.mp hv) (List.cons_prefix_cons.mpr ⟨rfl, huv⟩)
  simpa using this

theorem card_le_tails {S : Finset (List Bool)} (hnil : [] ∉ S) (b : Bool) :
    S.card ≤ (tails S b).card + (tails S (!b)).card := by
  have hsub : S ⊆ (tails S b).image (List.cons b) ∪ (tails S (!b)).image (List.cons (!b)) := by
    intro w hw
    cases w with
    | nil => exact absurd hw hnil
    | cons c w' =>
      simp only [Finset.mem_union, Finset.mem_image]
      by_cases hc : c = b
      · subst hc
        exact Or.inl ⟨w', mem_tails.mpr hw, rfl⟩
      · have : c = !b := by cases c <;> cases b <;> simp_all
        subst this
        exact Or.inr ⟨w', mem_tails.mpr hw, rfl⟩
  calc S.card ≤ ((tails S b).image (List.cons b) ∪
        (tails S (!b)).image (List.cons (!b))).card := Finset.card_le_card hsub
    _ ≤ ((tails S b).image (List.cons b)).card +
        ((tails S (!b)).image (List.cons (!b))).card := Finset.card_union_le _ _
    _ ≤ (tails S b).card + (tails S (!b)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-- Ağır yol adımı: ağır taraf `b` için özyinelemeli sonuç verildiğinde `S` için sonuç. -/
theorem heavy_step (S : Finset (List Bool)) (hnil : [] ∉ S) (b : Bool)
    (hheavy : (tails S (!b)).card ≤ (tails S b).card)
    (Pb : List Bool) (Tb : Finset (List Bool)) (hTb : Tb ⊆ tails S b)
    (hcard : (tails S b).card ≤ 2 ^ Tb.card) (hinj : Set.InjOn (fun q => lcp q Pb) Tb) :
    ∃ P : List Bool, ∃ T ⊆ S, S.card ≤ 2 ^ T.card ∧ Set.InjOn (fun q => lcp q P) T := by
  classical
  have himg_sub : Tb.image (List.cons b) ⊆ S := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact mem_tails.mp (hTb hw)
  have himg_card : (Tb.image (List.cons b)).card = Tb.card :=
    Finset.card_image_of_injective _ (fun _ _ h => List.cons_injective h)
  have himg_inj : Set.InjOn (fun q => lcp q (b :: Pb)) (Tb.image (List.cons b)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    simp only [lcp_cons_cons, ite_true, List.cons.injEq, true_and] at hxy
    rw [hinj hx' hy' hxy]
  have hS := card_le_tails hnil b
  rcases (tails S (!b)).eq_empty_or_nonempty with hl | ⟨w, hw⟩
  · refine ⟨b :: Pb, Tb.image (List.cons b), himg_sub, ?_, himg_inj⟩
    rw [himg_card]
    rw [hl, Finset.card_empty, Nat.add_zero] at hS
    exact le_trans hS hcard
  · have hnotin : (!b) :: w ∉ Tb.image (List.cons b) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro x _ hx
      have := (List.cons.inj hx).1
      cases b <;> simp at this
    refine ⟨b :: Pb, insert ((!b) :: w) (Tb.image (List.cons b)), ?_, ?_, ?_⟩
    · exact Finset.insert_subset (mem_tails.mp hw) himg_sub
    · rw [Finset.card_insert_of_notMem hnotin, himg_card, Nat.pow_succ]
      omega
    · have hlight : lcp ((!b) :: w) (b :: Pb) = [] := by
        cases b <;> simp [lcp_cons_cons]
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      have hne : ∀ z ∈ Tb.image (List.cons b), lcp z (b :: Pb) ≠ [] := by
        intro z hz
        simp only [Finset.mem_image] at hz
        obtain ⟨z', _, rfl⟩ := hz
        simp [lcp_cons_cons]
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exact absurd (hxy.symm.trans hlight) (hne y hy)
      · exact absurd (hxy.trans hlight) (hne x hx)
      · exact himg_inj hx hy hxy

/-- **Ağır yol (omurga) lemması.** Öneksiz bir `S` kümesinde, bir `P` yolu ve sarkma
noktaları farklı `T ⊆ S` vardır; `|S| ≤ 2^|T|`. -/
theorem heavy_path : ∀ (n : ℕ) (S : Finset (List Bool)), (∀ w ∈ S, w.length ≤ n) →
    PrefixFree S →
    ∃ P : List Bool, ∃ T ⊆ S, S.card ≤ 2 ^ T.card ∧ Set.InjOn (fun q => lcp q P) T := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hlen _
    refine ⟨[], S, subset_rfl, ?_, ?_⟩
    · exact le_of_lt (Nat.lt_two_pow_self)
    · intro x hx y hy _
      have hx0 := hlen x hx
      have hy0 := hlen y hy
      rw [Nat.le_zero, List.length_eq_zero_iff] at hx0 hy0
      rw [hx0, hy0]
  | succ n ih =>
    intro S hlen hpf
    by_cases hnil : [] ∈ S
    · have hS : S = {[]} := by
        ext w
        simp only [Finset.mem_singleton]
        constructor
        · intro hw
          exact (hpf [] hnil w hw List.nil_prefix).symm
        · rintro rfl
          exact hnil
      subst hS
      refine ⟨[], {[]}, subset_rfl, by simp, ?_⟩
      intro x hx y hy _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      rw [hx, hy]
    · have hlen_b : ∀ b, ∀ w ∈ tails S b, w.length ≤ n := by
        intro b w hw
        have := hlen _ (mem_tails.mp hw)
        simp only [List.length_cons] at this
        omega
      obtain ⟨P0, T0, hT0, hc0, hi0⟩ :=
        ih (tails S false) (hlen_b false) (tails_prefixFree hpf false)
      obtain ⟨P1, T1, hT1, hc1, hi1⟩ :=
        ih (tails S true) (hlen_b true) (tails_prefixFree hpf true)
      rcases le_total (tails S true).card (tails S false).card with h | h
      · exact heavy_step S hnil false h P0 T0 hT0 hc0 hi0
      · exact heavy_step S hnil true h P1 T1 hT1 hc1 hi1

end NexusPit
