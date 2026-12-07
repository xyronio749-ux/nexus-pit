import NexusPit.Construct1
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Count

/-!
NEXUS-PIT — NX-092 kurulum (2): okuma düğümleri, parçalar ve konumlar (madde 10.2–10.5).

Omurga birleşimi `U = OnSpine k P`. Bir **zincir düğümü** `U`'da, geçerli bir kapı ve tam bir
çocuğu `U`'da olan düğümdür; öteki çocuk **yan konumdur** (`sideOf`). `x`, zincir düğümü `c`'de
**okunur** (`ReadAt`): yan alt ağaçta bir `x` yaprağı vardır. Düğümün **parçası**, içinden geçen
omurgaların göstergesidir (`part`); aynı parçadaki düğümler bir zincir üzerindedir.

* `part_comparable`, `eq_of_part_length`: aynı parçadaki düğümler karşılaştırılabilir; derinlik
  düğümü belirler.
* `chain_child_dir`: zincir düğümünün altındaki omurga düğümleri `dirOf` yönündedir.
* `readAt_unique`: madde 8'in seçilmiş kümesinde bir okuma düğümünün değişkeni tektir.
* `card_readNodes_le_reads`: bir parçadaki okuma düğümü sayısı ≤ okuma sayısı (madde 10.5).
* `pos x T a` (`Nat.nth`): `x`'in `T` parçasındaki `a`'ıncı okumasının derinliği; `layer`
  (`Nat.count`) onun tersidir.
-/

namespace NexusPit

namespace Formula

section Reads

variable {K : Type*} (F : Formula K) (k : ℕ) (P : ℕ → List Bool)

/-- Kapı (toplama ya da çarpma). -/
def isGate : Formula K → Bool
  | add _ _ _ _ => true
  | mul _ _ _ _ => true
  | _ => false

/-- **Zincir düğümü.** -/
def IsChain (c : List Bool) : Prop :=
  OnSpine k P c ∧ (∃ G, F.subAt c = some G ∧ G.isGate = true) ∧
    (OnSpine k P (c ++ [false]) ↔ ¬ OnSpine k P (c ++ [true]))

/-- Omurgadaki çocuğun yönü. -/
def dirOf (c : List Bool) : Bool := decide (OnSpine k P (c ++ [true]))

/-- Yan konum. -/
def sideOf (c : List Bool) : List Bool := c ++ [!dirOf k P c]

/-- `x`, `c` zincir düğümünde okunur. -/
def ReadAt (x : ℕ) (c : List Bool) : Prop :=
  IsChain F k P c ∧ ∃ q, (q, x) ∈ F.leafList ∧ sideOf k P c <+: q

/-- Düğümün parçası: içinden geçen omurgaların göstergesi. -/
def part (c : List Bool) : Fin k → Bool := fun t => decide (c <+: P t)

/-- Omurga düğümlerinin sonlu kümesi. -/
def uset : Finset (List Bool) := (Finset.range k).biUnion (fun t => (P t).inits.toFinset)

/-- `x`'in `T` parçasındaki okuma düğümleri. -/
noncomputable def readNodes (x : ℕ) (T : Fin k → Bool) : Finset (List Bool) := by
  classical
  exact (uset k P).filter (fun c => ReadAt F k P x c ∧ part k P c = T)

/-- Okuma derinlikleri. -/
noncomputable def depths (x : ℕ) (T : Fin k → Bool) : Finset ℕ :=
  (readNodes F k P x T).image List.length

/-- `x`'in `T` parçasındaki `a`'ıncı okumasının derinliği. -/
noncomputable def pos (T : Fin k → Bool) (x a : ℕ) : ℕ :=
  Nat.nth (· ∈ depths F k P x T) a

/-- Derinlik `v`'deki okumanın katmanı. -/
noncomputable def layer (T : Fin k → Bool) (x v : ℕ) : ℕ := by
  classical
  exact Nat.count (· ∈ depths F k P x T) v

variable {F k P}

theorem onSpine_of_prefix {c d : List Bool} (h : OnSpine k P c) (hd : d <+: c) :
    OnSpine k P d := by
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨t, ht, hd.trans hc⟩

theorem part_comparable {c d : List Bool} (hc : OnSpine k P c) (h : part k P c = part k P d) :
    c <+: d ∨ d <+: c := by
  obtain ⟨t, ht, hct⟩ := hc
  have e := congrFun h ⟨t, ht⟩
  simp only [part, hct, decide_true] at e
  have hdt : d <+: P t := of_decide_eq_true e.symm
  exact List.prefix_or_prefix_of_prefix hct hdt

theorem eq_of_part_length {c d : List Bool} (hc : OnSpine k P c)
    (h : part k P c = part k P d) (hl : c.length = d.length) : c = d := by
  rcases part_comparable hc h with h1 | h1
  · exact h1.eq_of_length hl
  · exact (h1.eq_of_length hl.symm).symm

theorem part_le_of_prefix {c d : List Bool} (hd : d <+: c) (t : Fin k) :
    part k P c t = true → part k P d t = true := by
  intro h
  simp only [part, decide_eq_true_eq] at h ⊢
  exact hd.trans h

theorem chain_child_dir {c d : List Bool} (hc : IsChain F k P c) {b : Bool}
    (hb : c ++ [b] <+: d) (hd : OnSpine k P d) : b = dirOf k P c := by
  have hU : OnSpine k P (c ++ [b]) := onSpine_of_prefix hd hb
  obtain ⟨_, _, hx⟩ := hc
  cases b
  · have h2 : ¬ OnSpine k P (c ++ [true]) := hx.mp hU
    simp [dirOf, h2]
  · simp [dirOf, hU]

theorem chain_dir_onSpine {c : List Bool} (hc : IsChain F k P c) :
    OnSpine k P (c ++ [dirOf k P c]) ∧ ¬ OnSpine k P (sideOf k P c) := by
  obtain ⟨_, _, hx⟩ := hc
  by_cases h : OnSpine k P (c ++ [true])
  · have hf : ¬ OnSpine k P (c ++ [false]) := fun h' => (hx.mp h') h
    simp [dirOf, sideOf, h, hf]
  · have hf : OnSpine k P (c ++ [false]) := hx.mpr h
    simp [dirOf, sideOf, h, hf]

theorem chain_side_subAt {c : List Bool} (hc : IsChain F k P c) :
    ∃ G, F.subAt (sideOf k P c) = some G := by
  obtain ⟨_, ⟨G, hG, hgate⟩, _⟩ := hc
  rw [sideOf, subAt_child _ hG]
  cases G with
  | add α β L R =>
    generalize (!dirOf k P c) = b
    cases b <;> simp [subAt, subAt_nil]
  | mul α β L R =>
    generalize (!dirOf k P c) = b
    cases b <;> simp [subAt, subAt_nil]
  | leaf _ _ _ => simp [isGate] at hgate
  | const _ => simp [isGate] at hgate

/-- **Okuma düğümünün değişkeni tektir** (madde 8'in seçilmiş kümesinde). -/
theorem readAt_unique {I : Finset ℕ}
    (hside : ∀ c, ¬ OnSpine k P c → ∀ G, F.subAt c = some G →
      ((G.leafList.map Prod.snd).toFinset ∩ I).card ≤ 1)
    {x y : ℕ} {c : List Bool} (hx : x ∈ I) (hy : y ∈ I) (hrx : ReadAt F k P x c)
    (hry : ReadAt F k P y c) : x = y := by
  classical
  obtain ⟨G, hG⟩ := chain_side_subAt hrx.1
  have hcard := hside _ (chain_dir_onSpine hrx.1).2 G hG
  have mem : ∀ z, z ∈ I → ReadAt F k P z c → z ∈ (G.leafList.map Prod.snd).toFinset ∩ I := by
    intro z hz hrz
    obtain ⟨q, hq, hpre⟩ := hrz.2
    obtain ⟨e, rfl⟩ := hpre
    have := (mem_leafList_subAt _ F G hG e z).mpr hq
    simp only [Finset.mem_inter, List.mem_toFinset, List.mem_map, Prod.exists]
    exact ⟨⟨e, z, this, rfl⟩, hz⟩
  exact Finset.card_le_one.mp hcard x (mem x hx hrx) y (mem y hy hry)

theorem mem_uset_of_onSpine {c : List Bool} (h : OnSpine k P c) : c ∈ uset k P := by
  obtain ⟨t, ht, hct⟩ := h
  simp only [uset, Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset, List.mem_inits]
  exact ⟨t, ht, hct⟩

theorem mem_readNodes {x : ℕ} {T : Fin k → Bool} {c : List Bool} :
    c ∈ readNodes F k P x T ↔ ReadAt F k P x c ∧ part k P c = T := by
  classical
  simp only [readNodes, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨mem_uset_of_onSpine h.1.1.1, h⟩

theorem card_depths (x : ℕ) (T : Fin k → Bool) :
    (depths F k P x T).card = (readNodes F k P x T).card := by
  apply Finset.card_image_of_injOn
  intro c hc d hd hl
  rw [Finset.mem_coe, mem_readNodes] at hc hd
  exact eq_of_part_length hc.1.1.1 (hc.2.trans hd.2.symm) hl

/-- **Parçadaki okuma düğümü sayısı okuma sayısını aşmaz** (madde 10.5'in dayanağı). -/
theorem card_readNodes_le_reads (x : ℕ) (T : Fin k → Bool) :
    (readNodes F k P x T).card ≤ F.reads x := by
  classical
  -- her okuma düğümüne yan alt ağaçtaki bir x yaprağı
  have hex : ∀ c ∈ readNodes F k P x T,
      ∃ q, (q, x) ∈ F.leafList ∧ sideOf k P c <+: q := fun c hc =>
    ((mem_readNodes.mp hc).1).2
  choose! f hf using hex
  have hinj : Set.InjOn f (readNodes F k P x T) := by
    intro c hc d hd hcd
    have hc' := mem_readNodes.mp hc
    have hd' := mem_readNodes.mp hd
    by_contra hne
    have hcomp := part_comparable hc'.1.1.1 (hc'.2.trans hd'.2.symm)
    -- sığ olanın omurga yönü ile yan yönü ortak bir yaprağın önekleri olamaz
    have key : ∀ u v : List Bool, ReadAt F k P x u → ReadAt F k P x v → u <+: v → u ≠ v →
        f u = f v → (sideOf k P u <+: f u) → (sideOf k P v <+: f v) → False := by
      intro u v hu hv huv hne' hfe hsu hsv
      obtain ⟨w, hwv⟩ := huv
      have hw : w ≠ [] := by
        rintro rfl
        exact hne' (by simpa using hwv)
      obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil hw
      have hpre : u ++ [b] <+: v := ⟨w', by rw [← hwv]; simp⟩
      have hbd := chain_child_dir hu.1 hpre hv.1.1
      subst hbd
      have h1 : u ++ [dirOf k P u] <+: f v :=
        hpre.trans ((List.prefix_append _ _).trans hsv)
      have h2 : sideOf k P u <+: f v := hfe ▸ hsu
      have := List.prefix_or_prefix_of_prefix h1 h2
      simp only [sideOf] at this
      rcases this with h | h <;>
        · have := (List.prefix_append_right_inj u).mp h
          simp at this
    rcases hcomp with h | h
    · exact key c d hc'.1 hd'.1 h hne hcd (hf c hc).2 (hf d hd).2
    · exact key d c hd'.1 hc'.1 h (Ne.symm hne) hcd.symm (hf d hd).2 (hf c hc).2
  have hsub : (readNodes F k P x T).image f ⊆ (F.leafPos x).toFinset := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨c, hc, rfl⟩ := hq
    rw [List.mem_toFinset, mem_leafPos]
    exact (hf c hc).1
  calc (readNodes F k P x T).card = ((readNodes F k P x T).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (F.leafPos x).toFinset.card := Finset.card_le_card hsub
    _ ≤ (F.leafPos x).length := List.toFinset_card_le _
    _ = F.reads x := length_leafPos F x

/-! ### Konum ve katman -/

theorem pos_mem {x a : ℕ} {T : Fin k → Bool} (ha : a < (depths F k P x T).card) :
    pos F k P T x a ∈ depths F k P x T := by
  have hf : (Set.ofPred (· ∈ depths F k P x T)).Finite := (depths F k P x T).finite_toSet
  have hcard : hf.toFinset = depths F k P x T := by ext; simp
  exact Nat.nth_mem_of_lt_card hf (by rw [hcard]; exact ha)

theorem pos_strictMono {x a b : ℕ} {T : Fin k → Bool} (hab : a < b)
    (hb : b < (depths F k P x T).card) : pos F k P T x a < pos F k P T x b := by
  apply Nat.nth_lt_nth' hab
  intro hf
  have hcard : hf.toFinset = depths F k P x T := by ext; simp
  rw [hcard]
  exact hb

theorem pos_layer {x v : ℕ} {T : Fin k → Bool} (hv : v ∈ depths F k P x T) :
    pos F k P T x (layer F k P T x v) = v := by
  classical
  unfold pos layer
  convert Nat.nth_count (p := (· ∈ depths F k P x T)) hv

theorem layer_lt {x v : ℕ} {T : Fin k → Bool} (hv : v ∈ depths F k P x T) :
    layer F k P T x v < (depths F k P x T).card := by
  classical
  have hf : (Set.ofPred (· ∈ depths F k P x T)).Finite := (depths F k P x T).finite_toSet
  have hcard : hf.toFinset = depths F k P x T := by ext; simp
  unfold layer
  have := Nat.count_lt_card hf hv
  rw [hcard] at this
  convert this

end Reads

end Formula

end NexusPit
