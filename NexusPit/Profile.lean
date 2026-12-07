import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-!
NEXUS-PIT — NX-086 madde 6 (1/2): tam sıralama profili homojen kümede blok ayrışması.

NX-083 AC.1: bir parçada m ≥ 3 değişken olsun; her birinin c okuması var (konumlar
`p i 0 < … < p i (c-1)`) ve `i < j` için tam profil aynı. O zaman katmanlar `[0, c)` ardışık
aralıklara (bloklara) ayrılır: blok içinde her değişkenin o katmanlardaki okumaları art arda gelir,
değişkenler artan ya da azalan sıradadır; bloklar dizi boyunca sırayla dizilir.

* `ReadProfile I c p`: `I` değişkenleri; okumalar katmanda artan, konumlar ayrık, tam profil
  (`p i a < p j b`'nin doğruluk değeri) bütün `i < j` çiftlerinde aynı.
* `FwdAt`, `BwdAt`, `SepAt`: `a, a+1` katmanları ileri birleşik (IIJJ), geri birleşik (JJII),
  ayrık (iki `a` okuması iki `a+1` okumasından önce).
* `trichotomy` (AC.1 a): her sınır bu üçünden biridir. `SepAt.lt` (b): ayrık sınırda önceki
  katmanların bütün okumaları sonrakilerin hepsinden önce gelir.
* `not_fwd_bwd`, `not_bwd_fwd`, `run_dir` (c): birleşik bir koşunun yönü sabittir.
* `fwd_run`, `bwd_run` (d): m ≥ 3 ile koşu boyunca `i < j` ⇒ `i`'nin bütün okumaları
  `j`'ninkilerden önce (geri yönde sonra).
* `block_lemma`, `exists_block`, `block_decomposition` (e): her katman maksimal bir bloğa düşer;
  blokta değişkenler artan ya da azalan sırada ve her değişkenin okumaları art arda.
* `pEx`: m = 2 karşı örneği (sıra x₀ x₀ x₁ x₀ x₁ x₁): iki sınır da ileri birleşik ama blok
  ayrışması yok. m ≥ 3 koşulu gereklidir.
-/

namespace NexusPit

/-- Tam sıralama profili homojen okuma dizisi. `p i a`, `i` değişkeninin `a`'ıncı okumasının
(katmanının) dizideki konumudur. -/
structure ReadProfile (I : Finset ℕ) (c : ℕ) (p : ℕ → ℕ → ℕ) : Prop where
  mono : ∀ i ∈ I, ∀ b < c, ∀ a < b, p i a < p i b
  inj : ∀ i ∈ I, ∀ j ∈ I, ∀ a < c, ∀ b < c, p i a = p j b → i = j ∧ a = b
  hom : ∀ i ∈ I, ∀ j ∈ I, ∀ i' ∈ I, ∀ j' ∈ I, i < j → i' < j' →
    ∀ a < c, ∀ b < c, (p i a < p j b ↔ p i' a < p j' b)

/-- `a, a+1` ileri birleşik (IIJJ): `i < j` için `i`'nin iki okuması `j`'ninkilerden önce. -/
def FwdAt (I : Finset ℕ) (p : ℕ → ℕ → ℕ) (a : ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → p i (a + 1) < p j a

/-- `a, a+1` geri birleşik (JJII): `i < j` için `j`'nin iki okuması `i`'ninkilerden önce. -/
def BwdAt (I : Finset ℕ) (p : ℕ → ℕ → ℕ) (a : ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → p j (a + 1) < p i a

/-- `a, a+1` ayrık: bütün `a` okumaları bütün `a+1` okumalarından önce. -/
def SepAt (I : Finset ℕ) (p : ℕ → ℕ → ℕ) (a : ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, p i a < p j (a + 1)

/-- En az üç elemanlı kümede `i₀ < i₁ < i₂`. -/
theorem exists_three {I : Finset ℕ} (h : 3 ≤ I.card) :
    ∃ i0 ∈ I, ∃ i1 ∈ I, ∃ i2 ∈ I, i0 < i1 ∧ i1 < i2 := by
  classical
  have hI : I.Nonempty := Finset.card_pos.mp (by omega)
  have m0 := I.min'_mem hI
  have h1 : (I.erase (I.min' hI)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem m0]; omega)
  have m1 := (I.erase (I.min' hI)).min'_mem h1
  have h2 : ((I.erase (I.min' hI)).erase ((I.erase (I.min' hI)).min' h1)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem m1, Finset.card_erase_of_mem m0]; omega)
  have m2 := ((I.erase (I.min' hI)).erase ((I.erase (I.min' hI)).min' h1)).min'_mem h2
  exact ⟨_, m0, _, Finset.mem_of_mem_erase m1, _,
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase m2),
    Finset.min'_lt_of_mem_erase_min' I hI m1,
    Finset.min'_lt_of_mem_erase_min' _ h1 m2⟩

namespace ReadProfile

variable {I : Finset ℕ} {c : ℕ} {p : ℕ → ℕ → ℕ}

theorem lt_or_gt_of_layer_ne (h : ReadProfile I c p) {i j a b : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (ha : a < c) (hb : b < c) (hab : a ≠ b) : p i a < p j b ∨ p j b < p i a :=
  Nat.lt_or_gt_of_ne (fun e => hab (h.inj i hi j hj a ha b hb e).2)

theorem lt_or_gt_of_var_ne (h : ReadProfile I c p) {i j a b : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (ha : a < c) (hb : b < c) (hij : i ≠ j) : p i a < p j b ∨ p j b < p i a :=
  Nat.lt_or_gt_of_ne (fun e => hij (h.inj i hi j hj a ha b hb e).1)

theorem le_of_le (h : ReadProfile I c p) {i a b : ℕ} (hi : i ∈ I) (hab : a ≤ b) (hb : b < c) :
    p i a ≤ p i b := by
  rcases Nat.eq_or_lt_of_le hab with e | hlt
  · rw [e]
  · exact (h.mono i hi b hb a hlt).le

/-- **AC.1 (a): her sınır ileri birleşik, geri birleşik ya da ayrıktır.** -/
theorem trichotomy (h : ReadProfile I c p) {i0 i1 : ℕ} (h0 : i0 ∈ I) (h1 : i1 ∈ I)
    (h01 : i0 < i1) {a : ℕ} (ha : a + 1 < c) : FwdAt I p a ∨ BwdAt I p a ∨ SepAt I p a := by
  by_cases hF : p i0 (a + 1) < p i1 a
  · left
    intro i hi j hj hij
    exact (h.hom i hi j hj i0 h0 i1 h1 hij h01 (a + 1) ha a (by omega)).mpr hF
  · by_cases hB : p i1 (a + 1) < p i0 a
    · right; left
      intro i hi j hj hij
      have e := h.hom i hi j hj i0 h0 i1 h1 hij h01 a (by omega) (a + 1) ha
      rcases h.lt_or_gt_of_layer_ne hi hj (a := a) (b := a + 1) (by omega) ha (by omega)
        with h2 | h2
      · exact absurd (e.mp h2) (by omega)
      · exact h2
    · right; right
      intro i hi j hj
      rcases lt_trichotomy i j with hij | e | hij
      · have e := h.hom i hi j hj i0 h0 i1 h1 hij h01 a (by omega) (a + 1) ha
        apply e.mpr
        rcases h.lt_or_gt_of_layer_ne h0 h1 (a := a) (b := a + 1) (by omega) ha (by omega)
          with h2 | h2
        · exact h2
        · exact absurd h2 hB
      · rw [e]
        exact h.mono j hj (a + 1) ha a (by omega)
      · have e := h.hom j hj i hi i0 h0 i1 h1 hij h01 (a + 1) ha a (by omega)
        rcases h.lt_or_gt_of_layer_ne hi hj (a := a) (b := a + 1) (by omega) ha (by omega)
          with h2 | h2
        · exact h2
        · exact absurd (e.mp h2) hF

/-- **AC.1 (b): ayrık sınırda önceki katmanlar sonrakilerin hepsinden önce gelir.** -/
theorem SepAt.lt (h : ReadProfile I c p) {a : ℕ} (hs : SepAt I p a) {i j a' b' : ℕ}
    (hi : i ∈ I) (hj : j ∈ I) (ha' : a' ≤ a) (hb' : a < b') (hbc : b' < c) : p i a' < p j b' := by
  have e1 := h.le_of_le hi ha' (by omega)
  have e2 := h.le_of_le hj (show a + 1 ≤ b' by omega) hbc
  have e3 := hs i hi j hj
  omega

/-- İleri birleşik bir sınırdan hemen sonra geri birleşik sınır gelemez. -/
theorem not_fwd_bwd (h : ReadProfile I c p) {i0 i1 : ℕ} (h0 : i0 ∈ I) (h1 : i1 ∈ I)
    (h01 : i0 < i1) {a b : ℕ} (hF : FwdAt I p a) (hB : BwdAt I p b) (hab : b = a + 1)
    (hc : b + 1 < c) : False := by
  subst hab
  have e1 := hF i0 h0 i1 h1 h01
  have e2 := hB i0 h0 i1 h1 h01
  have e3 := h.mono i1 h1 (a + 1 + 1) hc a (by omega)
  omega

/-- Geri birleşik bir sınırdan hemen sonra ileri birleşik sınır gelemez. -/
theorem not_bwd_fwd (h : ReadProfile I c p) {i0 i1 : ℕ} (h0 : i0 ∈ I) (h1 : i1 ∈ I)
    (h01 : i0 < i1) {a b : ℕ} (hB : BwdAt I p a) (hF : FwdAt I p b) (hab : b = a + 1)
    (hc : b + 1 < c) : False := by
  subst hab
  have e1 := hB i0 h0 i1 h1 h01
  have e2 := hF i0 h0 i1 h1 h01
  have e3 := h.mono i0 h0 (a + 1 + 1) hc a (by omega)
  omega

/-- **AC.1 (c): birleşik bir koşunun yönü sabittir.** -/
theorem run_dir (h : ReadProfile I c p) {i0 i1 : ℕ} (h0 : i0 ∈ I) (h1 : i1 ∈ I)
    (h01 : i0 < i1) (u : ℕ) :
    ∀ v, v < c → (∀ a, u ≤ a → a < v → FwdAt I p a ∨ BwdAt I p a) →
      (∀ a, u ≤ a → a < v → FwdAt I p a) ∨ (∀ a, u ≤ a → a < v → BwdAt I p a) := by
  intro v
  induction v with
  | zero =>
    intro _ _
    left
    intro a _ ha
    omega
  | succ v ih =>
    intro hv hj
    have ih' := ih (by omega) (fun a ha1 ha2 => hj a ha1 (by omega))
    by_cases huv : u ≤ v
    · rcases hj v huv (by omega) with hF | hB
      · rcases ih' with hall | hall
        · left
          intro a ha1 ha2
          rcases Nat.lt_or_ge a v with hav | hav
          · exact hall a ha1 hav
          · rw [show a = v by omega]
            exact hF
        · by_cases huv' : u = v
          · left
            intro a ha1 ha2
            rw [show a = v by omega]
            exact hF
          · exact absurd (h.not_bwd_fwd h0 h1 h01 (hall (v - 1) (by omega) (by omega)) hF
              (by omega) (by omega)) id
      · rcases ih' with hall | hall
        · by_cases huv' : u = v
          · right
            intro a ha1 ha2
            rw [show a = v by omega]
            exact hB
          · exact absurd (h.not_fwd_bwd h0 h1 h01 (hall (v - 1) (by omega) (by omega)) hB
              (by omega) (by omega)) id
        · right
          intro a ha1 ha2
          rcases Nat.lt_or_ge a v with hav | hav
          · exact hall a ha1 hav
          · rw [show a = v by omega]
            exact hB
    · left
      intro a ha1 ha2
      omega

/-- **AC.1 (d), ileri yön (m ≥ 3).** İleri birleşik koşu `[u, v]` boyunca `i < j` için `i`'nin
bütün okumaları `j`'ninkilerden önce gelir: `p i v < p j u`. -/
theorem fwd_run (h : ReadProfile I c p) {i0 i1 i2 : ℕ} (h0 : i0 ∈ I) (h1 : i1 ∈ I)
    (h2 : i2 ∈ I) (h01 : i0 < i1) (h12 : i1 < i2) (u : ℕ) :
    ∀ v, u < v → v < c → (∀ a, u ≤ a → a < v → FwdAt I p a) →
      ∀ i ∈ I, ∀ j ∈ I, i < j → p i v < p j u := by
  intro v
  induction v with
  | zero =>
    intro huv
    omega
  | succ v ih =>
    intro huv hv hF i hi j hj hij
    by_cases hu : u = v
    · rw [← hu]
      exact hF u le_rfl (by omega) i hi j hj hij
    · have ih' := ih (by omega) (by omega) (fun a ha1 ha2 => hF a ha1 (by omega))
      have key : p i0 (v + 1) < p i2 u := by
        have e1 := hF v (by omega) (by omega) i0 h0 i1 h1 h01
        have e2 := ih' i1 h1 i2 h2 h12
        omega
      exact (h.hom i hi j hj i0 h0 i2 h2 hij (by omega) (v + 1) hv u (by omega)).mpr key

/-- **AC.1 (d), geri yön (m ≥ 3).** Geri birleşik koşu `[u, v]` boyunca `i < j` için `j`'nin
bütün okumaları `i`'ninkilerden önce gelir: `p j v < p i u`. -/
theorem bwd_run (h : ReadProfile I c p) {i0 i1 i2 : ℕ} (h0 : i0 ∈ I) (h1 : i1 ∈ I)
    (h2 : i2 ∈ I) (h01 : i0 < i1) (h12 : i1 < i2) (u : ℕ) :
    ∀ v, u < v → v < c → (∀ a, u ≤ a → a < v → BwdAt I p a) →
      ∀ i ∈ I, ∀ j ∈ I, i < j → p j v < p i u := by
  intro v
  induction v with
  | zero =>
    intro huv
    omega
  | succ v ih =>
    intro huv hv hB i hi j hj hij
    by_cases hu : u = v
    · rw [← hu]
      exact hB u le_rfl (by omega) i hi j hj hij
    · have ih' := ih (by omega) (by omega) (fun a ha1 ha2 => hB a ha1 (by omega))
      have key : p i2 (v + 1) < p i0 u := by
        have e1 := hB v (by omega) (by omega) i1 h1 i2 h2 h12
        have e2 := ih' i0 h0 i1 h1 h01
        omega
      have e := h.hom i hi j hj i0 h0 i2 h2 hij (by omega) u (by omega) (v + 1) hv
      rcases h.lt_or_gt_of_var_ne hi hj (a := u) (b := v + 1) (by omega) hv (by omega)
        with hlt | hgt
      · exact absurd (e.mp hlt) (by omega)
      · exact hgt

/-- **Blok sırası.** Bütün sınırları birleşik `[u, v]` aralığında değişkenler ya artan ya da
azalan sıradadır (m ≥ 3). `u = v` için tek katmanın sırası profilden gelir. -/
theorem block_order (h : ReadProfile I c p) (h3 : 3 ≤ I.card) {u v : ℕ} (huv : u ≤ v)
    (hv : v < c) (hjoin : ∀ a, u ≤ a → a < v → FwdAt I p a ∨ BwdAt I p a) :
    (∀ i ∈ I, ∀ j ∈ I, i < j → p i v < p j u) ∨
      (∀ i ∈ I, ∀ j ∈ I, i < j → p j v < p i u) := by
  obtain ⟨i0, h0, i1, h1, i2, h2, h01, h12⟩ := exists_three h3
  rcases Nat.eq_or_lt_of_le huv with e | hlt
  · subst e
    rcases h.lt_or_gt_of_var_ne h0 h1 (a := u) (b := u) hv hv (by omega) with hlt | hgt
    · left
      intro i hi j hj hij
      exact (h.hom i hi j hj i0 h0 i1 h1 hij h01 u hv u hv).mpr hlt
    · right
      intro i hi j hj hij
      have e := h.hom i hi j hj i0 h0 i1 h1 hij h01 u hv u hv
      rcases h.lt_or_gt_of_var_ne hi hj (a := u) (b := u) hv hv (by omega) with h' | h'
      · exact absurd (e.mp h') (by omega)
      · exact h'
  · rcases h.run_dir h0 h1 h01 u v hv hjoin with hF | hB
    · left
      exact h.fwd_run h0 h1 h2 h01 h12 u v hlt hv hF
    · right
      exact h.bwd_run h0 h1 h2 h01 h12 u v hlt hv hB

/-- **AC.1 (e), blok lemması.** `[u, v]` maksimal bir birleşik koşu olsun (sol ucu 0 ya da ayrık
bir sınır, sağ ucu son katman ya da ayrık bir sınır). m ≥ 3 ise: değişkenler blokta artan ya da
azalan sıradadır ve her değişkenin bloktaki okumaları art arda gelir (araya başka bir değişkenin
hiçbir okuması girmez). -/
theorem block_lemma (h : ReadProfile I c p) (h3 : 3 ≤ I.card) {u v : ℕ} (huv : u ≤ v)
    (hv : v < c) (hjoin : ∀ a, u ≤ a → a < v → FwdAt I p a ∨ BwdAt I p a)
    (hu : u = 0 ∨ SepAt I p (u - 1)) (hv' : v + 1 = c ∨ SepAt I p v) :
    ((∀ i ∈ I, ∀ j ∈ I, i < j → p i v < p j u) ∨
      (∀ i ∈ I, ∀ j ∈ I, i < j → p j v < p i u)) ∧
    ∀ i ∈ I, ∀ j ∈ I, j ≠ i → ∀ b < c, ¬ (p i u < p j b ∧ p j b < p i v) := by
  have ho := h.block_order h3 huv hv hjoin
  refine ⟨ho, ?_⟩
  rintro i hi j hj hji b hb ⟨hb1, hb2⟩
  by_cases hbu : b < u
  · rcases hu with hu0 | hs
    · omega
    · have := SepAt.lt h hs hj hi (a' := b) (b' := u) (by omega) (by omega) (by omega)
      omega
  · by_cases hbv : v < b
    · rcases hv' with hv0 | hs
      · omega
      · have := SepAt.lt h hs hi hj (a' := v) (b' := b) le_rfl hbv hb
        omega
    · have e1 := h.le_of_le hj (show u ≤ b by omega) hb
      have e2 := h.le_of_le hj (show b ≤ v by omega) hv
      rcases ho with hf | hbk <;> rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
      · have := hf j hj i hi hlt
        omega
      · have := hf i hi j hj hgt
        omega
      · have := hbk j hj i hi hlt
        omega
      · have := hbk i hi j hj hgt
        omega

/-- **Her katman maksimal bir birleşik koşuya düşer.** -/
theorem exists_block (h : ReadProfile I c p) {i0 i1 : ℕ} (h0 : i0 ∈ I) (h1 : i1 ∈ I)
    (h01 : i0 < i1) {b : ℕ} (hb : b < c) :
    ∃ u v, u ≤ b ∧ b ≤ v ∧ v < c ∧ (u = 0 ∨ SepAt I p (u - 1)) ∧
      (v + 1 = c ∨ SepAt I p v) ∧ ∀ a, u ≤ a → a < v → FwdAt I p a ∨ BwdAt I p a := by
  classical
  have hQ : ∃ u, u ≤ b ∧ ∀ a, u ≤ a → a < b → FwdAt I p a ∨ BwdAt I p a :=
    ⟨b, le_rfl, fun a h1 h2 => absurd h2 (by omega)⟩
  have hR : ∃ d, ¬ (b + d + 1 < c ∧ (FwdAt I p (b + d) ∨ BwdAt I p (b + d))) :=
    ⟨c, fun h' => by omega⟩
  obtain ⟨u, hu_def⟩ : ∃ u, u = Nat.find hQ := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d, d = Nat.find hR := ⟨_, rfl⟩
  have hu : u ≤ b ∧ ∀ a, u ≤ a → a < b → FwdAt I p a ∨ BwdAt I p a := by
    rw [hu_def]
    exact Nat.find_spec hQ
  have hmin : ∀ m, m < u → ¬ (m ≤ b ∧ ∀ a, m ≤ a → a < b → FwdAt I p a ∨ BwdAt I p a) := by
    intro m hm
    rw [hu_def] at hm
    exact Nat.find_min hQ hm
  have hd : ¬ (b + d + 1 < c ∧ (FwdAt I p (b + d) ∨ BwdAt I p (b + d))) := by
    rw [hd_def]
    exact Nat.find_spec hR
  have hdmin : ∀ e, e < d → b + e + 1 < c ∧ (FwdAt I p (b + e) ∨ BwdAt I p (b + e)) := by
    intro e he
    rw [hd_def] at he
    exact not_not.mp (Nat.find_min hR he)
  have hvc : b + d < c := by
    by_cases hd0 : d = 0
    · omega
    · have := (hdmin (d - 1) (by omega)).1
      omega
  refine ⟨u, b + d, hu.1, by omega, hvc, ?_, ?_, ?_⟩
  · by_cases hu0 : u = 0
    · exact Or.inl hu0
    · right
      have hnj : ¬ (FwdAt I p (u - 1) ∨ BwdAt I p (u - 1)) := by
        intro hj
        refine hmin (u - 1) (by omega) ⟨by omega, fun a ha1 ha2 => ?_⟩
        rcases Nat.eq_or_lt_of_le ha1 with e | hlt
        · rw [← e]
          exact hj
        · exact hu.2 a (by omega) ha2
      rcases h.trichotomy h0 h1 h01 (a := u - 1) (by omega) with hF | hB | hS
      · exact absurd (Or.inl hF) hnj
      · exact absurd (Or.inr hB) hnj
      · exact hS
  · by_cases hc : b + d + 1 < c
    · right
      have hnj : ¬ (FwdAt I p (b + d) ∨ BwdAt I p (b + d)) := fun hj => hd ⟨hc, hj⟩
      rcases h.trichotomy h0 h1 h01 (a := b + d) hc with hF | hB | hS
      · exact absurd (Or.inl hF) hnj
      · exact absurd (Or.inr hB) hnj
      · exact hS
    · left
      omega
  · intro a ha1 ha2
    by_cases hab : a < b
    · exact hu.2 a ha1 hab
    · have := (hdmin (a - b) (by omega)).2
      rwa [show b + (a - b) = a by omega] at this

/-- **AC.1, bütün hâliyle (blok ayrışması).** m ≥ 3 ve tam profil homojen olsun. Her `b`
katmanı, iki ucu ayrık sınır (ya da dizinin ucu) olan bir `[u, v]` bloğuna düşer; blokta
değişkenler artan ya da azalan sıradadır ve her değişkenin bloktaki okumaları art arda gelir.
Ayrık sınırlarda önceki blokların bütün okumaları sonrakilerden önce gelir (`SepAt.lt`). -/
theorem block_decomposition (h : ReadProfile I c p) (h3 : 3 ≤ I.card) {b : ℕ} (hb : b < c) :
    ∃ u v, u ≤ b ∧ b ≤ v ∧ v < c ∧ (u = 0 ∨ SepAt I p (u - 1)) ∧
      (v + 1 = c ∨ SepAt I p v) ∧
      ((∀ i ∈ I, ∀ j ∈ I, i < j → p i v < p j u) ∨
        (∀ i ∈ I, ∀ j ∈ I, i < j → p j v < p i u)) ∧
      ∀ i ∈ I, ∀ j ∈ I, j ≠ i → ∀ b' < c, ¬ (p i u < p j b' ∧ p j b' < p i v) := by
  obtain ⟨i0, h0, i1, h1, i2, h2, h01, h12⟩ := exists_three h3
  obtain ⟨u, v, hub, hbv, hvc, hu, hv, hjoin⟩ := h.exists_block h0 h1 h01 hb
  exact ⟨u, v, hub, hbv, hvc, hu, hv, h.block_lemma h3 (by omega) hvc hjoin hu hv⟩

end ReadProfile

/-- **m = 2 karşı örneği.** Sıra `x₀ x₀ x₁ x₀ x₁ x₁`: `x₀` konum 0, 1, 3; `x₁` konum 2, 4, 5. -/
def pEx (i a : ℕ) : ℕ := if i = 0 then [0, 1, 3].getD a 0 else [2, 4, 5].getD a 0

theorem pEx_profile : ReadProfile (Finset.range 2) 3 pEx :=
  ⟨by decide, by decide, by decide⟩

/-- Karşı örnekte iki sınır da ileri birleşik ve uçlar dizinin uçları (tek maksimal blok). -/
theorem pEx_fwd : FwdAt (Finset.range 2) pEx 0 ∧ FwdAt (Finset.range 2) pEx 1 := by
  unfold FwdAt
  decide

/-- **m ≥ 3 gereklidir.** Karşı örnekte blok `[0, 2]` ne artan ne azalan sıradadır ve `x₁`'in
ilk okuması `x₀`'ın okumalarının arasına girer. -/
theorem pEx_not_block :
    ¬ ((∀ i ∈ Finset.range 2, ∀ j ∈ Finset.range 2, i < j → pEx i 2 < pEx j 0) ∨
        (∀ i ∈ Finset.range 2, ∀ j ∈ Finset.range 2, i < j → pEx j 2 < pEx i 0)) ∧
      (pEx 0 0 < pEx 1 0 ∧ pEx 1 0 < pEx 0 2) := by
  decide

end NexusPit
