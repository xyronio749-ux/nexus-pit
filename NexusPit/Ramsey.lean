import NexusPit.Profile
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators

/-!
NEXUS-PIT — NX-086 madde 6 (2/2): tam sıralama profili ve Ramsey seçimi.

NX-082 AG.1: iki değişkenin okumalarının tam sırası (öteki değişkenler silinince kalan sıra)
çiftin rengidir. AG.2: Ramsey teoremiyle bütün çiftlerin aynı profile sahip olduğu bir küme
seçilir. AG.5: açık sınır, "sıralı güvercin yuvası seçimleri" ile.

* `exists_chain`: sıralı seçim zinciri. `S` yeterince büyükse `L` elemanlı bir `V ⊆ S` ve
  `f` vardır: `x < y` (ikisi de `V`'de) için `col x y = f x`.
* `ordered_ramsey`: `chainBound r (r·t + 1) ≤ |S|` ise aynı renkli `t + 1` elemanlı bir küme
  vardır (`r` renk sayısı). `chainBound_le`: `chainBound r L ≤ (r + 1)^L`; `ramsey_bound_le_nx`:
  AG.5'teki `(r + 1)^(r(t' − 1) + 2)` sınırı (`t' = t + 1`) da yeter.
* `profile`: çiftin tam profili `(a, b) ↦ [p i a < p j b]`; `card_profile_colors`: en çok
  `2^(c·c)` renk.
* `exists_homogeneous_profile`: büyük bir değişken kümesinden tam profili homojen bir alt küme.
* `profile_block_decomposition`: madde 6 birleşik biçimi (Ramsey + AC.1 blok ayrışması).

Not (sabit farkı): NX profil sayısını `c(q) = C(2q, q)` ile sayıyor (gerçekleşebilen sıralar).
Burada renk tipi bütün Boole matrisleri, `2^(q·q)` renk. Bu yalnız açık `N(k)` sabitini büyütür;
teoremin biçimi aynıdır.
-/

namespace NexusPit

/-- Sıralı seçim zinciri için gereken boyut: `g 0 = 0`, `g (L+1) = r · g L + 1`. -/
def chainBound (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => r * chainBound r L + 1

theorem chainBound_le (r : ℕ) : ∀ L, chainBound r L ≤ (r + 1) ^ L
  | 0 => by simp [chainBound]
  | L + 1 => by
      have ih := chainBound_le r L
      have hpos : 1 ≤ (r + 1) ^ L := Nat.one_le_pow _ _ (Nat.succ_pos r)
      rw [chainBound, Nat.pow_succ, Nat.mul_succ, Nat.mul_comm ((r + 1) ^ L) r]
      exact Nat.add_le_add (Nat.mul_le_mul_left r ih) hpos

/-- **Sıralı seçim zinciri.** -/
theorem exists_chain {κ : Type*} [Fintype κ] (col : ℕ → ℕ → κ) :
    ∀ (L : ℕ) (S : Finset ℕ), chainBound (Fintype.card κ) L ≤ S.card →
      ∃ V ⊆ S, V.card = L ∧ ∃ f : ℕ → κ, ∀ x ∈ V, ∀ y ∈ V, x < y → col x y = f x := by
  classical
  intro L
  induction L with
  | zero =>
    intro S _
    exact ⟨∅, Finset.empty_subset _, rfl, fun _ => col 0 0, by simp⟩
  | succ L ih =>
    intro S hS
    have : Nonempty κ := ⟨col 0 0⟩
    rw [chainBound] at hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hvS := S.min'_mem hne
    have hcard : (Finset.univ : Finset κ).card * chainBound (Fintype.card κ) L ≤
        (S.erase (S.min' hne)).card := by
      rw [Finset.card_univ, Finset.card_erase_of_mem hvS]
      omega
    obtain ⟨κ0, -, hκ0⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f := col (S.min' hne)) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty hcard
    obtain ⟨V', hV'T, hV'card, f', hf'⟩ := ih _ hκ0
    have hV'S : ∀ x ∈ V', x ∈ S.erase (S.min' hne) ∧ col (S.min' hne) x = κ0 := by
      intro x hx
      exact Finset.mem_filter.mp (hV'T hx)
    have hgt : ∀ x ∈ V', S.min' hne < x := fun x hx =>
      Finset.min'_lt_of_mem_erase_min' S hne (hV'S x hx).1
    have hvV' : S.min' hne ∉ V' := fun h => lt_irrefl _ (hgt _ h)
    refine ⟨insert (S.min' hne) V', ?_, ?_, Function.update f' (S.min' hne) κ0, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hvS
      · exact Finset.mem_of_mem_erase (hV'S x hx).1
    · rw [Finset.card_insert_of_notMem hvV', hV'card]
    · intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact absurd hxy (lt_irrefl _)
        · rw [Function.update_self]
          exact (hV'S y hy).2
      · have hxv : x ≠ S.min' hne := ne_of_gt (hgt x hx)
        rcases hy with rfl | hy
        · exact absurd (lt_trans (hgt x hx) hxy) (lt_irrefl _)
        · rw [Function.update_of_ne hxv]
          exact hf' x hx y hy hxy

/-- **Sıralı Ramsey teoremi (iki elemanlı alt kümeler, `r` renk).** `S` en az
`chainBound r (r·t + 1)` elemanlıysa, bütün çiftleri aynı renkte olan `t + 1` elemanlı bir
`H ⊆ S` vardır. -/
theorem ordered_ramsey {κ : Type*} [Fintype κ] (col : ℕ → ℕ → κ) (t : ℕ)
    (S : Finset ℕ) (hS : chainBound (Fintype.card κ) (Fintype.card κ * t + 1) ≤ S.card) :
    ∃ H ⊆ S, t + 1 ≤ H.card ∧ ∃ κ0 : κ, ∀ x ∈ H, ∀ y ∈ H, x < y → col x y = κ0 := by
  classical
  obtain ⟨V, hVS, hVcard, f, hf⟩ := exists_chain col _ S hS
  have hn : (Finset.univ : Finset κ).card * t < V.card := by
    rw [Finset.card_univ, hVcard]
    omega
  obtain ⟨κ0, -, hκ0⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (fun _ _ => Finset.mem_univ _) hn
  refine ⟨V.filter (fun x => f x = κ0), (Finset.filter_subset _ _).trans hVS, hκ0, κ0, ?_⟩
  intro x hx y hy hxy
  rw [Finset.mem_filter] at hx hy
  rw [hf x hx.1 y hy.1 hxy, hx.2]

/-- AG.5'teki sınır `(r + 1)^(r(t' − 1) + 2)` (`t' = t + 1`) da yeter. -/
theorem ramsey_bound_le_nx (r t : ℕ) :
    chainBound r (r * t + 1) ≤ (r + 1) ^ (r * t + 2) :=
  le_trans (chainBound_le r _) (Nat.pow_le_pow_right (Nat.succ_pos r) (Nat.le_succ _))

/-- Çiftin tam profili: `(a, b) ↦ [p i a < p j b]`. Değişken içindeki sıra sabit olduğundan bu,
öteki değişkenler silinince kalan sıranın tamamıdır. -/
def profile (c : ℕ) (p : ℕ → ℕ → ℕ) (i j : ℕ) : Fin c → Fin c → Bool :=
  fun a b => decide (p i a < p j b)

/-- Profil renklerinin sayısı `2^(c·c)`. -/
theorem card_profile_colors (c : ℕ) : Fintype.card (Fin c → Fin c → Bool) = 2 ^ (c * c) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← Nat.pow_mul]

/-- **Tam profili homojen alt küme (AG.1 + AG.2'nin Ramsey adımı).** -/
theorem exists_homogeneous_profile (X : Finset ℕ) (c : ℕ) (p : ℕ → ℕ → ℕ)
    (hmono : ∀ i ∈ X, ∀ b < c, ∀ a < b, p i a < p i b)
    (hinj : ∀ i ∈ X, ∀ j ∈ X, ∀ a < c, ∀ b < c, p i a = p j b → i = j ∧ a = b) (t : ℕ)
    (hX : chainBound (2 ^ (c * c)) (2 ^ (c * c) * t + 1) ≤ X.card) :
    ∃ H ⊆ X, t + 1 ≤ H.card ∧ ReadProfile H c p := by
  rw [← card_profile_colors] at hX
  obtain ⟨H, hHX, hHcard, κ0, hκ0⟩ := ordered_ramsey (profile c p) t X hX
  refine ⟨H, hHX, hHcard, ⟨fun i hi => hmono i (hHX hi),
    fun i hi j hj => hinj i (hHX hi) j (hHX hj), ?_⟩⟩
  intro i hi j hj i' hi' j' hj' hij hij' a ha b hb
  have e : profile c p i j = profile c p i' j' := (hκ0 i hi j hj hij).trans
    (hκ0 i' hi' j' hj' hij').symm
  have e2 := congrFun (congrFun e ⟨a, ha⟩) ⟨b, hb⟩
  simp only [profile] at e2
  exact decide_eq_decide.mp e2

/-- **Madde 6, birleşik biçim.** Her değişkenin `c` okuması olsun (katmanda artan, konumlar
ayrık). `X` en az `chainBound (2^(c·c)) (2^(c·c)·t + 1)` elemanlı ve `t ≥ 2` ise tam profili
homojen, en az `t + 1` elemanlı bir `H ⊆ X` vardır ve `H` üzerinde her katman, uçları ayrık
sınır olan bir bloğa düşer: blokta değişkenler artan ya da azalan sırada, her değişkenin
bloktaki okumaları art arda. -/
theorem profile_block_decomposition (X : Finset ℕ) (c : ℕ) (p : ℕ → ℕ → ℕ)
    (hmono : ∀ i ∈ X, ∀ b < c, ∀ a < b, p i a < p i b)
    (hinj : ∀ i ∈ X, ∀ j ∈ X, ∀ a < c, ∀ b < c, p i a = p j b → i = j ∧ a = b) (t : ℕ)
    (ht : 2 ≤ t) (hX : chainBound (2 ^ (c * c)) (2 ^ (c * c) * t + 1) ≤ X.card) :
    ∃ H ⊆ X, t + 1 ≤ H.card ∧ ReadProfile H c p ∧
      ∀ b < c, ∃ u v, u ≤ b ∧ b ≤ v ∧ v < c ∧ (u = 0 ∨ SepAt H p (u - 1)) ∧
        (v + 1 = c ∨ SepAt H p v) ∧
        ((∀ i ∈ H, ∀ j ∈ H, i < j → p i v < p j u) ∨
          (∀ i ∈ H, ∀ j ∈ H, i < j → p j v < p i u)) ∧
        ∀ i ∈ H, ∀ j ∈ H, j ≠ i → ∀ b' < c, ¬ (p i u < p j b' ∧ p j b' < p i v) := by
  obtain ⟨H, hHX, hHcard, hH⟩ := exists_homogeneous_profile X c p hmono hinj t hX
  exact ⟨H, hHX, hHcard, hH, fun b hb => hH.block_decomposition (by omega) hb⟩

end NexusPit
