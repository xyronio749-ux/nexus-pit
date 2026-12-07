import NexusPit.Profile

/-!
NEXUS-PIT — NX-092 madde 10.4: blok başlangıcı ve okuma sırası.

AC.1 blok ayrışmasının yuva atamasında kullanılan biçimi.

* `bstart a`: `a` katmanının ait olduğu maksimal birleşik koşunun başlangıcı (en küçük `u ≤ a`
  ki `[u, a)` sınırlarının hepsi birleşik).
* `bstart_mono`, `bstart_eq_of_joined`, `exists_sep_of_bstart_lt`.
* `bwdOf u`: blok yönü (iki sabit değişkenin `u` katmanındaki sırasından).
* `read_order` (m ≥ 3): dizide önce gelen okumanın blok başlangıcı daha küçük ya da eşittir;
  eşitse değişkenler aynıdır ya da blok yönünde sıralıdır.
-/

namespace NexusPit

namespace ReadProfile

variable {I : Finset ℕ} {c : ℕ} {p : ℕ → ℕ → ℕ}

/-- `a` katmanının blok başlangıcı. -/
noncomputable def bstart (I : Finset ℕ) (p : ℕ → ℕ → ℕ) (a : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨a, le_rfl, fun b h1 h2 => absurd h2 (by omega)⟩ :
    ∃ u, u ≤ a ∧ ∀ b, u ≤ b → b < a → FwdAt I p b ∨ BwdAt I p b)

theorem bstart_spec (a : ℕ) : bstart I p a ≤ a ∧
    ∀ b, bstart I p a ≤ b → b < a → FwdAt I p b ∨ BwdAt I p b := by
  classical
  unfold bstart
  exact Nat.find_spec (⟨a, le_rfl, fun b h1 h2 => absurd h2 (by omega)⟩ :
    ∃ u, u ≤ a ∧ ∀ b, u ≤ b → b < a → FwdAt I p b ∨ BwdAt I p b)

theorem bstart_le_of {a u : ℕ} (hu : u ≤ a)
    (hj : ∀ b, u ≤ b → b < a → FwdAt I p b ∨ BwdAt I p b) : bstart I p a ≤ u := by
  classical
  unfold bstart
  exact Nat.find_min' _ ⟨hu, hj⟩

theorem bstart_mono {a a' : ℕ} (h : a ≤ a') : bstart I p a ≤ bstart I p a' := by
  obtain ⟨h1, h2⟩ := bstart_spec (I := I) (p := p) a'
  by_cases hu : bstart I p a' ≤ a
  · exact bstart_le_of hu (fun b hb1 hb2 => h2 b hb1 (by omega))
  · exact le_trans (bstart_spec (I := I) (p := p) a).1 (by omega)

theorem bstart_eq_of_joined {a a' : ℕ} (h : a ≤ a')
    (hj : ∀ b, a ≤ b → b < a' → FwdAt I p b ∨ BwdAt I p b) :
    bstart I p a' = bstart I p a := by
  apply le_antisymm
  · obtain ⟨h1, h2⟩ := bstart_spec (I := I) (p := p) a
    apply bstart_le_of (by omega)
    intro b hb1 hb2
    by_cases hba : b < a
    · exact h2 b hb1 hba
    · exact hj b (by omega) hb2
  · exact bstart_mono h

theorem exists_sep_of_bstart_lt {a a' : ℕ} (h : a ≤ a') (hlt : bstart I p a < bstart I p a') :
    ∃ s, a ≤ s ∧ s < a' ∧ ¬ (FwdAt I p s ∨ BwdAt I p s) := by
  by_contra hc
  push Not at hc
  have := bstart_eq_of_joined (I := I) (p := p) h (fun b hb1 hb2 => by
    by_contra hn
    exact hn (by
      have := hc b hb1 hb2
      exact this))
  omega

/-- Blok yönü: `i₀ < i₁` için `u` katmanında `i₁` önce geliyorsa geri. -/
def bwdOf (p : ℕ → ℕ → ℕ) (i0 i1 u : ℕ) : Bool := decide (p i1 u < p i0 u)

/-- **Okuma sırası.** Dizide önce gelen okumanın blok başlangıcı daha küçük ya da eşittir;
eşitse değişkenler aynıdır ya da blok yönünde sıralıdır (m ≥ 3). -/
theorem read_order (h : ReadProfile I c p) (h3 : 3 ≤ I.card) {i0 i1 : ℕ} (h0 : i0 ∈ I)
    (h1 : i1 ∈ I) (h01 : i0 < i1) {x y a b : ℕ} (hx : x ∈ I) (hy : y ∈ I) (ha : a < c)
    (hb : b < c) (hlt : p x a < p y b) :
    bstart I p a ≤ bstart I p b ∧
      (bstart I p a = bstart I p b →
        x = y ∨ (if bwdOf p i0 i1 (bstart I p a) then y < x else x < y)) := by
  constructor
  · by_contra hc
    push Not at hc
    have hba : b < a := by
      by_contra hab
      push Not at hab
      exact absurd (bstart_mono (I := I) (p := p) hab) (by omega)
    obtain ⟨s, hs1, hs2, hns⟩ := exists_sep_of_bstart_lt (I := I) (p := p) hba.le hc
    rcases h.trichotomy h0 h1 h01 (a := s) (by omega) with hF | hB | hS
    · exact hns (Or.inl hF)
    · exact hns (Or.inr hB)
    · have := SepAt.lt h hS hy hx (a' := b) (b' := a) hs1 (by omega) ha
      omega
  · intro heq
    set u := bstart I p a with hu
    have hua := (bstart_spec (I := I) (p := p) a).1
    have hub : bstart I p b ≤ b := (bstart_spec (I := I) (p := p) b).1
    set v := max a b with hv
    have hjoin : ∀ s, u ≤ s → s < v → FwdAt I p s ∨ BwdAt I p s := by
      intro s hs1 hs2
      by_cases hsa : s < a
      · exact (bstart_spec (I := I) (p := p) a).2 s hs1 hsa
      · have hsb : s < b := by omega
        exact (bstart_spec (I := I) (p := p) b).2 s (by omega) hsb
    have hvc : v < c := by omega
    rcases h.block_order h3 (u := u) (v := v) (by omega) hvc hjoin with hf | hbk
    · have hdir : bwdOf p i0 i1 u = false := by
        have e1 := hf i0 h0 i1 h1 h01
        have e2 := h.le_of_le h0 (show u ≤ v by omega) hvc
        simp only [bwdOf, decide_eq_false_iff_not]
        omega
      rw [hdir]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases lt_trichotomy x y with hxy | rfl | hxy
      · exact Or.inr hxy
      · exact Or.inl rfl
      · exfalso
        have e1 := hf y hy x hx hxy
        have e2 := h.le_of_le hy (show b ≤ v by omega) hvc
        have e3 := h.le_of_le hx (show u ≤ a by omega) ha
        omega
    · have hdir : bwdOf p i0 i1 u = true := by
        have e1 := hbk i0 h0 i1 h1 h01
        have e2 := h.le_of_le h1 (show u ≤ v by omega) hvc
        simp only [bwdOf, decide_eq_true_eq]
        omega
      rw [hdir]
      simp only [↓reduceIte]
      rcases lt_trichotomy x y with hxy | rfl | hxy
      · exfalso
        have e1 := hbk x hx y hy hxy
        have e2 := h.le_of_le hy (show b ≤ v by omega) hvc
        have e3 := h.le_of_le hx (show u ≤ a by omega) ha
        omega
      · exact Or.inl rfl
      · exact Or.inr hxy

end ReadProfile

end NexusPit
