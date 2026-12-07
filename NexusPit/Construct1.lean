import NexusPit.SlotRep
import NexusPit.SideRoot
import NexusPit.Normalize
import Mathlib.Algebra.MvPolynomial.Supported

/-!
NEXUS-PIT — NX-092 kurulum (1): konum ve kısıtlama yardımcıları.

* `subAt_append`: konum birleştirme.
* `subAt_restrict`, `mem_leafList_restrict`: kısıtlama formülün şeklini korur; yaprakları seçilen
  değişkenlerin yapraklarıdır.
* `restrict_const_of_no_sel`, `restrict_supported`: seçilmiş yaprağı olmayan alt formül
  kısıtlamadan sonra sabittir; tek seçilmiş değişkeni `y` olan alt formül `{y}`'ye bağlıdır.
* `mem_used_imp`, `mem_labs_imp`: kullanılan yuva ve etiketlerin tanık düğümleri.
-/

namespace NexusPit

namespace Formula

open MvPolynomial

section Pos

variable {K : Type*}

theorem subAt_nil (F : Formula K) : F.subAt [] = some F := by
  cases F <;> rfl

theorem subAt_append : ∀ (c e : List Bool) (F : Formula K),
    F.subAt (c ++ e) = (F.subAt c).bind (fun G => G.subAt e)
  | [], e, F => by simp [subAt_nil]
  | b :: c, e, F => by
      cases F with
      | leaf i a b' => simp [subAt]
      | const d => simp [subAt]
      | add α β L R => cases b <;> simp [subAt, subAt_append c e]
      | mul α β L R => cases b <;> simp [subAt, subAt_append c e]

theorem subAt_child {F G : Formula K} {c : List Bool} (b : Bool) (hG : F.subAt c = some G) :
    F.subAt (c ++ [b]) = G.subAt [b] := by
  rw [subAt_append, hG]
  rfl

end Pos

section RestrictPos

variable {K M : Type*} [Field K] [Field M] (S : ℕ → Prop) [DecidablePred S] (φ : K →+* M)
  (cc : ℕ → M)

theorem subAt_restrict : ∀ (c : List Bool) (F : Formula K),
    (F.restrict S φ cc).subAt c = (F.subAt c).map (restrict S φ cc)
  | [], F => by simp [subAt_nil]
  | b :: c, F => by
      cases F with
      | leaf i a b' =>
        unfold restrict
        split_ifs <;> simp [subAt]
      | const d => simp [restrict, subAt]
      | add α β L R => cases b <;> simp [restrict, subAt, subAt_restrict c]
      | mul α β L R => cases b <;> simp [restrict, subAt, subAt_restrict c]

theorem mem_leafList_restrict : ∀ (F : Formula K) (q : List Bool) (x : ℕ),
    (q, x) ∈ (F.restrict S φ cc).leafList ↔ (q, x) ∈ F.leafList ∧ S x
  | leaf i a b, q, x => by
      unfold restrict
      split_ifs with h
      · simp only [leafList, List.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨rfl, rfl⟩, h⟩
        · rintro ⟨h1, _⟩
          exact h1
      · simp only [leafList, List.not_mem_nil, List.mem_singleton, Prod.mk.injEq, false_iff]
        rintro ⟨⟨_, rfl⟩, hs⟩
        exact h hs
  | const d, q, x => by simp [restrict, leafList]
  | add α β L R, q, x => by
      simp only [restrict, leafList, List.mem_append, List.mem_map, Prod.exists]
      constructor
      · rintro (⟨q', x', hq, he⟩ | ⟨q', x', hq, he⟩) <;>
          simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
        · obtain ⟨h1, h2⟩ := (mem_leafList_restrict L q' x').mp hq
          exact ⟨Or.inl ⟨q', x', h1, rfl⟩, h2⟩
        · obtain ⟨h1, h2⟩ := (mem_leafList_restrict R q' x').mp hq
          exact ⟨Or.inr ⟨q', x', h1, rfl⟩, h2⟩
      · rintro ⟨(⟨q', x', hq, he⟩ | ⟨q', x', hq, he⟩), hs⟩ <;>
          simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
        · exact Or.inl ⟨q', x', (mem_leafList_restrict L q' x').mpr ⟨hq, hs⟩, rfl⟩
        · exact Or.inr ⟨q', x', (mem_leafList_restrict R q' x').mpr ⟨hq, hs⟩, rfl⟩
  | mul α β L R, q, x => by
      simp only [restrict, leafList, List.mem_append, List.mem_map, Prod.exists]
      constructor
      · rintro (⟨q', x', hq, he⟩ | ⟨q', x', hq, he⟩) <;>
          simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
        · obtain ⟨h1, h2⟩ := (mem_leafList_restrict L q' x').mp hq
          exact ⟨Or.inl ⟨q', x', h1, rfl⟩, h2⟩
        · obtain ⟨h1, h2⟩ := (mem_leafList_restrict R q' x').mp hq
          exact ⟨Or.inr ⟨q', x', h1, rfl⟩, h2⟩
      · rintro ⟨(⟨q', x', hq, he⟩ | ⟨q', x', hq, he⟩), hs⟩ <;>
          simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
        · exact Or.inl ⟨q', x', (mem_leafList_restrict L q' x').mpr ⟨hq, hs⟩, rfl⟩
        · exact Or.inr ⟨q', x', (mem_leafList_restrict R q' x').mpr ⟨hq, hs⟩, rfl⟩

theorem vars_restrict_imp (F : Formula K) {x : ℕ}
    (hx : x ∈ (F.restrict S φ cc).toPoly.vars) : S x ∧ ∃ q, (q, x) ∈ F.leafList := by
  classical
  have h := vars_toPoly_subset (F.restrict S φ cc) hx
  simp only [List.mem_toFinset, List.mem_map, Prod.exists] at h
  obtain ⟨q, x', hq, rfl⟩ := h
  obtain ⟨h1, h2⟩ := (mem_leafList_restrict S φ cc F q x').mp hq
  exact ⟨h2, q, h1⟩

/-- Seçilmiş yaprağı olmayan alt formül kısıtlamadan sonra sabittir. -/
theorem restrict_const_of_no_sel (F : Formula K)
    (h : ∀ q x, (q, x) ∈ F.leafList → ¬ S x) : ∃ a, (F.restrict S φ cc).toPoly = C a := by
  classical
  refine ⟨((F.restrict S φ cc).toPoly).coeff 0, ?_⟩
  apply vars_eq_empty_iff_eq_C.mp
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hs, q, hq⟩ := vars_restrict_imp S φ cc F hx
  exact h q x hq hs

/-- Tek seçilmiş değişkeni `y` olan alt formül kısıtlamadan sonra yalnız `y`'ye bağlıdır. -/
theorem restrict_supported (F : Formula K) (y : ℕ)
    (h : ∀ q x, (q, x) ∈ F.leafList → S x → x = y) :
    (F.restrict S φ cc).toPoly ∈ supported M ({y} : Set ℕ) := by
  classical
  rw [mem_supported]
  intro x hx
  obtain ⟨hs, q, hq⟩ := vars_restrict_imp S φ cc F (Finset.mem_coe.mp hx)
  exact h q x hq hs

end RestrictPos

section Witness

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]
variable (U : List Bool → Prop) [DecidablePred U] (slot : List Bool → Option σ)
  (lab : List Bool → ℕ)

omit [Field K] in
/-- **Kullanılan yuvanın tanık düğümü.** -/
theorem mem_used_imp : ∀ (G : Formula K) (c : List Bool) (τ : σ), τ ∈ used U slot G c →
    ∃ e, (∃ H, G.subAt e = some H) ∧ slot (c ++ e) = some τ
  | add α β L R, c, τ, h => by
      by_cases h1 : U (c ++ [false]) <;> by_cases h2 : U (c ++ [true]) <;>
        simp only [used, h1, h2, ↓reduceIte, Finset.mem_union, Option.mem_toFinset,
          Option.mem_def] at h
      · rcases h with h | h
        · obtain ⟨e, ⟨H, hH⟩, hs⟩ := mem_used_imp L _ τ h
          exact ⟨false :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs⟩
        · obtain ⟨e, ⟨H, hH⟩, hs⟩ := mem_used_imp R _ τ h
          exact ⟨true :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs⟩
      · rcases h with h | h
        · exact ⟨[], ⟨_, subAt_nil _⟩, by simpa using h⟩
        · obtain ⟨e, ⟨H, hH⟩, hs⟩ := mem_used_imp L _ τ h
          exact ⟨false :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs⟩
      · rcases h with h | h
        · exact ⟨[], ⟨_, subAt_nil _⟩, by simpa using h⟩
        · obtain ⟨e, ⟨H, hH⟩, hs⟩ := mem_used_imp R _ τ h
          exact ⟨true :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs⟩
      · simp at h
  | mul α β L R, c, τ, h => by
      by_cases h1 : U (c ++ [false]) <;> by_cases h2 : U (c ++ [true]) <;>
        simp only [used, h1, h2, ↓reduceIte, Finset.mem_union, Option.mem_toFinset,
          Option.mem_def] at h
      · rcases h with h | h
        · obtain ⟨e, ⟨H, hH⟩, hs⟩ := mem_used_imp L _ τ h
          exact ⟨false :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs⟩
        · obtain ⟨e, ⟨H, hH⟩, hs⟩ := mem_used_imp R _ τ h
          exact ⟨true :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs⟩
      · rcases h with h | h
        · exact ⟨[], ⟨_, subAt_nil _⟩, by simpa using h⟩
        · obtain ⟨e, ⟨H, hH⟩, hs⟩ := mem_used_imp L _ τ h
          exact ⟨false :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs⟩
      · rcases h with h | h
        · exact ⟨[], ⟨_, subAt_nil _⟩, by simpa using h⟩
        · obtain ⟨e, ⟨H, hH⟩, hs⟩ := mem_used_imp R _ τ h
          exact ⟨true :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs⟩
      · simp at h
  | leaf _ _ _, _, _, h => by simp [used] at h
  | const _, _, _, h => by simp [used] at h

omit [Field K] in
/-- **Görülen etiketin tanık düğümü.** -/
theorem mem_labs_imp : ∀ (G : Formula K) (c : List Bool) (τ : σ) (y : ℕ),
    y ∈ labs U slot lab G c τ →
      ∃ e, (∃ H, G.subAt e = some H) ∧ slot (c ++ e) = some τ ∧ lab (c ++ e) = y
  | add α β L R, c, τ, y, h => by
      by_cases h1 : U (c ++ [false]) <;> by_cases h2 : U (c ++ [true]) <;>
        simp only [labs, h1, h2, ↓reduceIte, Finset.mem_union] at h
      · rcases h with h | h
        · obtain ⟨e, ⟨H, hH⟩, hs, hl⟩ := mem_labs_imp L _ τ y h
          exact ⟨false :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs, by simpa using hl⟩
        · obtain ⟨e, ⟨H, hH⟩, hs, hl⟩ := mem_labs_imp R _ τ y h
          exact ⟨true :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs, by simpa using hl⟩
      · rcases h with h | h
        · split_ifs at h with hs
          · exact ⟨[], ⟨_, subAt_nil _⟩, by simpa using hs,
              by simpa using (Finset.mem_singleton.mp h).symm⟩
          · simp at h
        · obtain ⟨e, ⟨H, hH⟩, hs, hl⟩ := mem_labs_imp L _ τ y h
          exact ⟨false :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs, by simpa using hl⟩
      · rcases h with h | h
        · split_ifs at h with hs
          · exact ⟨[], ⟨_, subAt_nil _⟩, by simpa using hs,
              by simpa using (Finset.mem_singleton.mp h).symm⟩
          · simp at h
        · obtain ⟨e, ⟨H, hH⟩, hs, hl⟩ := mem_labs_imp R _ τ y h
          exact ⟨true :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs, by simpa using hl⟩
      · simp at h
  | mul α β L R, c, τ, y, h => by
      by_cases h1 : U (c ++ [false]) <;> by_cases h2 : U (c ++ [true]) <;>
        simp only [labs, h1, h2, ↓reduceIte, Finset.mem_union] at h
      · rcases h with h | h
        · obtain ⟨e, ⟨H, hH⟩, hs, hl⟩ := mem_labs_imp L _ τ y h
          exact ⟨false :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs, by simpa using hl⟩
        · obtain ⟨e, ⟨H, hH⟩, hs, hl⟩ := mem_labs_imp R _ τ y h
          exact ⟨true :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs, by simpa using hl⟩
      · rcases h with h | h
        · split_ifs at h with hs
          · exact ⟨[], ⟨_, subAt_nil _⟩, by simpa using hs,
              by simpa using (Finset.mem_singleton.mp h).symm⟩
          · simp at h
        · obtain ⟨e, ⟨H, hH⟩, hs, hl⟩ := mem_labs_imp L _ τ y h
          exact ⟨false :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs, by simpa using hl⟩
      · rcases h with h | h
        · split_ifs at h with hs
          · exact ⟨[], ⟨_, subAt_nil _⟩, by simpa using hs,
              by simpa using (Finset.mem_singleton.mp h).symm⟩
          · simp at h
        · obtain ⟨e, ⟨H, hH⟩, hs, hl⟩ := mem_labs_imp R _ τ y h
          exact ⟨true :: e, ⟨H, by simpa [subAt] using hH⟩, by simpa using hs, by simpa using hl⟩
      · simp at h
  | leaf _ _ _, _, _, _, h => by simp [labs] at h
  | const _, _, _, _, h => by simp [labs] at h

end Witness

end Formula

end NexusPit
