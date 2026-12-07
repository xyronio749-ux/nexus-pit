import NexusPit.Construct2
import NexusPit.Blocks
import NexusPit.Hardness

/-!
NEXUS-PIT — NX-092 kurulum (3): yuva ve etiket ataması.

`Setup`: madde 8 seçimi (`hside`), uç temizliği (`hend`, madde 10.1), eşit okuma sayıları
(`hcnt`, madde 10.3), parça başına homojen profil (`hprof`, madde 10.4).

Bir zincir düğümünün yuvası, kendi parçasında kendisine en yakın üst-ya-da-kendisi okuma
düğümünün (parça, blok başlangıcı) çiftidir; etiketi o okumanın değişkenidir.

* `mono_near`: aynı parçada aşağı inildikçe (blok, etiket) monotondur (`read_order`'dan).
-/

namespace NexusPit

namespace Formula

section Slots

variable {K : Type*} (F : Formula K) (k : ℕ) (P : ℕ → List Bool) (H : Finset ℕ)

/-- **Kurulum varsayımları.** -/
structure Setup (I : Finset ℕ) (i0 i1 : ℕ) (cnt : (Fin k → Bool) → ℕ) : Prop where
  hk : 0 < k
  hread : F.ReadK k
  hside : ∀ c, ¬ OnSpine k P c → ∀ G, F.subAt c = some G →
    ((G.leafList.map Prod.snd).toFinset ∩ I).card ≤ 1
  hHI : H ⊆ I
  h3 : 3 ≤ H.card
  hi0 : i0 ∈ H
  hi1 : i1 ∈ H
  h01 : i0 < i1
  hcnt : ∀ T, ∀ x ∈ H, (depths F k P x T).card = cnt T
  hprof : ∀ T, ReadProfile H (cnt T) (fun x a => pos F k P T x a)
  hend : ∀ c, OnSpine k P c → ∀ G, F.subAt c = some G →
    (G.isGate = false ∨ (¬ OnSpine k P (c ++ [false]) ∧ ¬ OnSpine k P (c ++ [true]))) →
    ∀ q x, (q, x) ∈ G.leafList → x ∉ H

/-- `d`, `H`'den bir değişkenin okuma düğümü. -/
def IsReadH (d : List Bool) : Prop := ∃ x ∈ H, ReadAt F k P x d

/-- Okuma düğümünün değişkeni. -/
noncomputable def readVar (d : List Bool) : ℕ := by
  classical
  exact if h : IsReadH F k P H d then Classical.choose h else 0

/-- `c`'nin `d` derinliğindeki öneki, `c`'nin parçasında bir okuma düğümü. -/
def NearP (c : List Bool) (d : ℕ) : Prop :=
  IsReadH F k P H (c.take d) ∧ part k P (c.take d) = part k P c

/-- `c`'nin parçasında üstünde-ya-da-kendisinde bir okuma var. -/
def HasNear (c : List Bool) : Prop := ∃ d ≤ c.length, NearP F k P H c d

/-- En yakın üst okumanın derinliği. -/
noncomputable def nearDepth (c : List Bool) : ℕ := by
  classical
  exact Nat.findGreatest (NearP F k P H c) c.length

/-- En yakın üst okuma düğümü. -/
noncomputable def nearRead (c : List Bool) : List Bool := c.take (nearDepth F k P H c)

/-- Blok başlangıcı (en yakın üst okumanın katmanından). -/
noncomputable def blockOf (c : List Bool) : ℕ :=
  ReadProfile.bstart H (fun x a => pos F k P (part k P c) x a)
    (layer F k P (part k P c) (readVar F k P H (nearRead F k P H c))
      (nearRead F k P H c).length)

/-- **Yuva.** -/
noncomputable def slotC (c : List Bool) : Option ((Fin k → Bool) × Fin (k + 1)) := by
  classical
  exact if IsChain F k P c ∧ HasNear F k P H c then
    some (part k P c, ⟨min (blockOf F k P H c) k, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  else none

/-- **Etiket.** -/
noncomputable def labC (c : List Bool) : ℕ := readVar F k P H (nearRead F k P H c)

/-- **Yuva yönü.** -/
noncomputable def bwdC (i0 i1 : ℕ) (τ : (Fin k → Bool) × Fin (k + 1)) : Bool :=
  ReadProfile.bwdOf (fun x a => pos F k P τ.1 x a) i0 i1 τ.2

variable {F k P H}

theorem readVar_spec {d : List Bool} (h : IsReadH F k P H d) :
    readVar F k P H d ∈ H ∧ ReadAt F k P (readVar F k P H d) d := by
  classical
  unfold readVar
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

theorem readVar_eq {I : Finset ℕ}
    (hside : ∀ c, ¬ OnSpine k P c → ∀ G, F.subAt c = some G →
      ((G.leafList.map Prod.snd).toFinset ∩ I).card ≤ 1) (hHI : H ⊆ I)
    {x : ℕ} {d : List Bool} (hx : x ∈ H) (hr : ReadAt F k P x d) :
    readVar F k P H d = x := by
  have hs := readVar_spec (F := F) (k := k) (P := P) (H := H) ⟨x, hx, hr⟩
  exact readAt_unique hside (hHI hs.1) (hHI hx) hs.2 hr

theorem nearDepth_spec {c : List Bool} (h : HasNear F k P H c) :
    nearDepth F k P H c ≤ c.length ∧ NearP F k P H c (nearDepth F k P H c) := by
  classical
  obtain ⟨d, hd, hp⟩ := h
  unfold nearDepth
  exact ⟨Nat.findGreatest_le _, Nat.findGreatest_spec hd hp⟩

theorem le_nearDepth {c : List Bool} {d : ℕ} (hd : d ≤ c.length) (hp : NearP F k P H c d) :
    d ≤ nearDepth F k P H c := by
  classical
  unfold nearDepth
  exact Nat.le_findGreatest hd hp

theorem nearRead_prefix (c : List Bool) : nearRead F k P H c <+: c := List.take_prefix _ _

theorem nearRead_length {c : List Bool} (h : HasNear F k P H c) :
    (nearRead F k P H c).length = nearDepth F k P H c := by
  rw [nearRead, List.length_take]
  exact min_eq_left (nearDepth_spec h).1

theorem nearRead_read {c : List Bool} (h : HasNear F k P H c) :
    IsReadH F k P H (nearRead F k P H c) ∧ part k P (nearRead F k P H c) = part k P c :=
  (nearDepth_spec h).2

/-- Kendisi okuma düğümüyse en yakın üst okuma kendisidir. -/
theorem nearRead_self {c : List Bool} (h : IsReadH F k P H c) :
    HasNear F k P H c ∧ nearRead F k P H c = c := by
  have hp : NearP F k P H c c.length :=
    ⟨by rw [List.take_length]; exact h, by rw [List.take_length]⟩
  have hn : HasNear F k P H c := ⟨c.length, le_rfl, hp⟩
  refine ⟨hn, ?_⟩
  have h1 := le_nearDepth le_rfl hp
  have h2 := (nearDepth_spec hn).1
  rw [nearRead, show nearDepth F k P H c = c.length by omega, List.take_length]

/-- Aşağıdaki aynı parçalı düğümün de üst okuması vardır ve daha derindir. -/
theorem near_of_prefix {c c' : List Bool} (hcc : c <+: c')
    (hpart : part k P c = part k P c') (h : HasNear F k P H c) :
    HasNear F k P H c' ∧ nearDepth F k P H c ≤ nearDepth F k P H c' ∧
      nearRead F k P H c = c'.take (nearDepth F k P H c) := by
  obtain ⟨hd, hp⟩ := nearDepth_spec h
  have htake : c.take (nearDepth F k P H c) = c'.take (nearDepth F k P H c) := by
    obtain ⟨w, rfl⟩ := hcc
    rw [List.take_append_of_le_length hd]
  have hp' : NearP F k P H c' (nearDepth F k P H c) := by
    simp only [NearP] at hp ⊢
    rw [← htake, ← hpart]
    exact hp
  have hd' : nearDepth F k P H c ≤ c'.length := le_trans hd hcc.length_le
  exact ⟨⟨_, hd', hp'⟩, le_nearDepth hd' hp', htake⟩

end Slots

section Mono

variable {K : Type*} {F : Formula K} {k : ℕ} {P : ℕ → List Bool} {H I : Finset ℕ}
  {i0 i1 : ℕ} {cnt : (Fin k → Bool) → ℕ}

theorem read_depth_mem {c : List Bool}
    (h : HasNear F k P H c) :
    readVar F k P H (nearRead F k P H c) ∈ H ∧
      (nearRead F k P H c).length ∈
        depths F k P (readVar F k P H (nearRead F k P H c)) (part k P c) := by
  obtain ⟨hr, hpart⟩ := nearRead_read h
  have hs := readVar_spec hr
  refine ⟨hs.1, ?_⟩
  rw [depths, Finset.mem_image]
  exact ⟨_, mem_readNodes.mpr ⟨hs.2, hpart⟩, rfl⟩

theorem cnt_le_k (hS : Setup F k P H I i0 i1 cnt) (T : Fin k → Bool) {x : ℕ} (hx : x ∈ H) :
    cnt T ≤ k := by
  rw [← hS.hcnt T x hx, card_depths]
  exact le_trans (card_readNodes_le_reads x T) (hS.hread x)

theorem blockOf_lt (hS : Setup F k P H I i0 i1 cnt) {c : List Bool} (h : HasNear F k P H c) :
    blockOf F k P H c < k := by
  obtain ⟨hx, hm⟩ := read_depth_mem h
  have h1 := (ReadProfile.bstart_spec (I := H)
    (p := fun x a => pos F k P (part k P c) x a)
    (layer F k P (part k P c) (readVar F k P H (nearRead F k P H c))
      (nearRead F k P H c).length)).1
  have h2 := layer_lt hm
  rw [hS.hcnt _ _ hx] at h2
  have h3 := cnt_le_k hS (part k P c) hx
  unfold blockOf
  omega

/-- **Monotonluk.** Aynı parçada `c`'nin altındaki `c'` için (blok, etiket) monotondur. -/
theorem mono_near (hS : Setup F k P H I i0 i1 cnt) {c c' : List Bool} (hcc : c <+: c')
    (hpart : part k P c = part k P c') (h : HasNear F k P H c) :
    HasNear F k P H c' ∧ blockOf F k P H c ≤ blockOf F k P H c' ∧
      (blockOf F k P H c = blockOf F k P H c' →
        labC F k P H c = labC F k P H c' ∨
          (if ReadProfile.bwdOf (fun x a => pos F k P (part k P c) x a) i0 i1
              (blockOf F k P H c) then labC F k P H c' < labC F k P H c
            else labC F k P H c < labC F k P H c')) := by
  obtain ⟨h', hle, htake⟩ := near_of_prefix hcc hpart h
  refine ⟨h', ?_⟩
  set T := part k P c with hT
  set r := nearRead F k P H c with hr
  set r' := nearRead F k P H c' with hr'
  have hrr' : r = c'.take (nearDepth F k P H c) := htake
  have hlen : r.length = nearDepth F k P H c := nearRead_length h
  have hlen' : r'.length = nearDepth F k P H c' := nearRead_length h'
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · -- aynı okuma düğümü
    have e : r = r' := by rw [hrr', hr', nearRead, ← heq]
    have eb : blockOf F k P H c = blockOf F k P H c' := by
      unfold blockOf
      rw [← hpart, ← hr, ← hr', e]
    refine ⟨eb.le, fun _ => Or.inl ?_⟩
    unfold labC
    rw [← hr, ← hr', e]
  · obtain ⟨hx, hmx⟩ := read_depth_mem h
    obtain ⟨hy, hmy⟩ := read_depth_mem h'
    rw [← hpart] at hmy
    have hpos : pos F k P T (readVar F k P H r) (layer F k P T (readVar F k P H r) r.length) <
        pos F k P T (readVar F k P H r') (layer F k P T (readVar F k P H r') r'.length) := by
      rw [pos_layer hmx, pos_layer hmy, hlen, hlen']
      exact hlt
    have ha := layer_lt hmx
    have hb := layer_lt hmy
    rw [hS.hcnt _ _ hx] at ha
    rw [hS.hcnt _ _ hy] at hb
    have ro := (hS.hprof T).read_order hS.h3 hS.hi0 hS.hi1 hS.h01 hx hy ha hb hpos
    have eb' : blockOf F k P H c' = ReadProfile.bstart H (fun x a => pos F k P T x a)
        (layer F k P T (readVar F k P H r') r'.length) := by
      unfold blockOf
      rw [← hpart]
    refine ⟨?_, fun heqb => ?_⟩
    · rw [eb']
      exact ro.1
    · have := ro.2 (by rw [← eb']; exact heqb)
      exact this

end Mono

end Formula

end NexusPit
