import NexusPit.Chain
import NexusPit.Restrict

/-!
NEXUS-PIT — NX-092: α = 0 kapılarının ve a = 0 yapraklarının sabitlere indirgenmesi.

`norm`: `α = 0` kapısı `const β`'ya, `a = 0` yaprağı `const b`'ye iner (β ve b sabit terimleri
korunur). Polinom değişmez, okuma sayısı artmaz, NX hipotezi korunur ve sonuç `WellFormed` olur.
Böylece madde 11'in varsayımlarına `α ≠ 0` eklenmesi gerekmez.

`WellFormed.restrict`: birebir bir katsayı homomorfizmasıyla kısıtlama biçim koşulunu korur.
-/

namespace NexusPit

namespace Formula

open MvPolynomial

section Norm

variable {K : Type*} [Field K] [DecidableEq K]

/-- α = 0 kapılarını ve a = 0 yapraklarını sabitlere indirger. -/
def norm : Formula K → Formula K
  | leaf i a b => if a = 0 then const b else leaf i a b
  | const c => const c
  | add α β L R => if α = 0 then const β else add α β (norm L) (norm R)
  | mul α β L R => if α = 0 then const β else mul α β (norm L) (norm R)

theorem toPoly_norm : ∀ F : Formula K, (norm F).toPoly = F.toPoly
  | leaf i a b => by
      unfold norm
      split_ifs with h
      · simp [toPoly, h]
      · rfl
  | const c => rfl
  | add α β L R => by
      unfold norm
      split_ifs with h
      · simp [toPoly, h]
      · simp [toPoly, toPoly_norm L, toPoly_norm R]
  | mul α β L R => by
      unfold norm
      split_ifs with h
      · simp [toPoly, h]
      · simp [toPoly, toPoly_norm L, toPoly_norm R]

theorem reads_norm_le (i : ℕ) : ∀ F : Formula K, (norm F).reads i ≤ F.reads i
  | leaf j a b => by
      unfold norm
      split_ifs <;> simp [reads]
  | const c => le_rfl
  | add α β L R => by
      unfold norm
      split_ifs
      · simp [reads]
      · exact Nat.add_le_add (reads_norm_le i L) (reads_norm_le i R)
  | mul α β L R => by
      unfold norm
      split_ifs
      · simp [reads]
      · exact Nat.add_le_add (reads_norm_le i L) (reads_norm_le i R)

theorem ReadK.norm {k : ℕ} {F : Formula K} (h : F.ReadK k) : (norm F).ReadK k :=
  fun i => le_trans (reads_norm_le i F) (h i)

theorem wellFormed_norm : ∀ F : Formula K, (norm F).WellFormed
  | leaf i a b => by
      unfold norm
      split_ifs with h
      · trivial
      · exact h
  | const c => trivial
  | add α β L R => by
      unfold norm
      split_ifs with h
      · trivial
      · exact ⟨h, wellFormed_norm L, wellFormed_norm R⟩
  | mul α β L R => by
      unfold norm
      split_ifs with h
      · trivial
      · exact ⟨h, wellFormed_norm L, wellFormed_norm R⟩

/-- `norm F`'nin her alt formülünün polinomu, `F`'nin bir alt formülünün polinomudur. -/
theorem subs_norm : ∀ (F : Formula K), ∀ G ∈ (norm F).subs, ∃ G' ∈ F.subs, G.toPoly = G'.toPoly
  | leaf i a b, G, hG => by
      unfold norm at hG
      split_ifs at hG with h
      · simp only [subs, List.mem_singleton] at hG
        subst hG
        exact ⟨leaf i a b, mem_subs_self _, by simp [toPoly, h]⟩
      · exact ⟨G, hG, rfl⟩
  | const c, G, hG => ⟨G, hG, rfl⟩
  | add α β L R, G, hG => by
      unfold norm at hG
      split_ifs at hG with h
      · simp only [subs, List.mem_singleton] at hG
        subst hG
        exact ⟨add α β L R, mem_subs_self _, by simp [toPoly, h]⟩
      · simp only [subs, List.mem_cons, List.mem_append] at hG
        rcases hG with rfl | hG | hG
        · exact ⟨add α β L R, mem_subs_self _, by simp [toPoly, toPoly_norm]⟩
        · obtain ⟨G', hG', e⟩ := subs_norm L G hG
          exact ⟨G', by simp [subs, hG'], e⟩
        · obtain ⟨G', hG', e⟩ := subs_norm R G hG
          exact ⟨G', by simp [subs, hG'], e⟩
  | mul α β L R, G, hG => by
      unfold norm at hG
      split_ifs at hG with h
      · simp only [subs, List.mem_singleton] at hG
        subst hG
        exact ⟨mul α β L R, mem_subs_self _, by simp [toPoly, h]⟩
      · simp only [subs, List.mem_cons, List.mem_append] at hG
        rcases hG with rfl | hG | hG
        · exact ⟨mul α β L R, mem_subs_self _, by simp [toPoly, toPoly_norm]⟩
        · obtain ⟨G', hG', e⟩ := subs_norm L G hG
          exact ⟨G', by simp [subs, hG'], e⟩
        · obtain ⟨G', hG', e⟩ := subs_norm R G hG
          exact ⟨G', by simp [subs, hG'], e⟩

/-- **Normalleştirme NX hipotezini korur.** -/
theorem NonzeroAtZero.norm {F : Formula K} (h : F.NonzeroAtZero) :
    (Formula.norm F).NonzeroAtZero := by
  intro G hG
  cases F with
  | leaf i a b =>
    unfold Formula.norm at hG
    split_ifs at hG <;> simp [properSubs] at hG
  | const c => simp [Formula.norm, properSubs] at hG
  | add α β L R =>
    unfold Formula.norm at hG
    split_ifs at hG with hα
    · simp [properSubs] at hG
    · simp only [properSubs, List.mem_append] at hG
      rcases hG with hG | hG
      · obtain ⟨G', hG', e⟩ := subs_norm L G hG
        rw [e]
        exact h G' (by simp [properSubs, hG'])
      · obtain ⟨G', hG', e⟩ := subs_norm R G hG
        rw [e]
        exact h G' (by simp [properSubs, hG'])
  | mul α β L R =>
    unfold Formula.norm at hG
    split_ifs at hG with hα
    · simp [properSubs] at hG
    · simp only [properSubs, List.mem_append] at hG
      rcases hG with hG | hG
      · obtain ⟨G', hG', e⟩ := subs_norm L G hG
        rw [e]
        exact h G' (by simp [properSubs, hG'])
      · obtain ⟨G', hG', e⟩ := subs_norm R G hG
        rw [e]
        exact h G' (by simp [properSubs, hG'])

end Norm

section RestrictWF

variable {K M : Type*} [Field K] [Field M]

/-- **Birebir katsayı homomorfizmasıyla kısıtlama biçim koşulunu korur.** -/
theorem WellFormed.restrict (S : ℕ → Prop) [DecidablePred S] (φ : K →+* M) (c : ℕ → M) :
    ∀ F : Formula K, F.WellFormed → (F.restrict S φ c).WellFormed
  | leaf i a b, h => by
      unfold Formula.restrict
      split_ifs
      · exact (map_ne_zero φ).mpr h
      · trivial
  | const _, _ => trivial
  | add α β L R, h => ⟨(map_ne_zero φ).mpr h.1, WellFormed.restrict S φ c L h.2.1,
      WellFormed.restrict S φ c R h.2.2⟩
  | mul α β L R, h => ⟨(map_ne_zero φ).mpr h.1, WellFormed.restrict S φ c L h.2.1,
      WellFormed.restrict S φ c R h.2.2⟩

end RestrictWF

end Formula

end NexusPit
