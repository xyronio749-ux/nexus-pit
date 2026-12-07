import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad

/-!
NEXUS-PIT — NX-086: aritmetik formül veri tipi.

Formül ikili bir ağaçtır. Yaprak `a · x_i + b` (atomik afin ifade) ya da sabittir; kapılar
etiketlidir: `α · (L + R) + β` ve `α · (L · R) + β`. Değişkenler ℕ ile indekslenir.

Bu dosya:
* `toPoly` (formülün polinomu), `reads` (bir değişkenin yaprak sayısı), `ReadK`;
* alt formüller (`subs`, `properSubs`) ve NX hipotezi `NonzeroAtZero`
  (kök dışındaki her alt formülün 0'daki değeri sıfırdan farklı);
* değişken başına derece ≤ okuma sayısı;
* değişken sıfırlama (`zeroVars`) ve kaydırma (`shift`) işlemlerinin polinomu doğru
  dönüştürdüğünü, okuma sayısını artırmadığını ve `NonzeroAtZero`'yu koruduğunu
  kanıtlar.
-/

namespace NexusPit

/-- Aritmetik formül. -/
inductive Formula (K : Type*) where
  /-- Yaprak: `a · x_i + b`. -/
  | leaf (i : ℕ) (a b : K)
  /-- Sabit yaprak. -/
  | const (c : K)
  /-- Toplama kapısı: `α · (L + R) + β`. -/
  | add (α β : K) (L R : Formula K)
  /-- Çarpma kapısı: `α · (L · R) + β`. -/
  | mul (α β : K) (L R : Formula K)

namespace Formula

section Data

variable {K : Type*}

/-- `x_i`'nin yaprak sayısı. -/
def reads (i : ℕ) : Formula K → ℕ
  | leaf j _ _ => if j = i then 1 else 0
  | const _ => 0
  | add _ _ L R => L.reads i + R.reads i
  | mul _ _ L R => L.reads i + R.reads i

/-- Read-k: her değişken en çok k yaprakta. -/
def ReadK (k : ℕ) (F : Formula K) : Prop := ∀ i, F.reads i ≤ k

/-- Kendisi dahil bütün alt formüller. -/
def subs : Formula K → List (Formula K)
  | leaf i a b => [leaf i a b]
  | const c => [const c]
  | add α β L R => add α β L R :: (L.subs ++ R.subs)
  | mul α β L R => mul α β L R :: (L.subs ++ R.subs)

/-- Kök dışındaki alt formüller (yapraklar dahil). -/
def properSubs : Formula K → List (Formula K)
  | leaf _ _ _ => []
  | const _ => []
  | add _ _ L R => L.subs ++ R.subs
  | mul _ _ L R => L.subs ++ R.subs

/-- `Z` sağlayan değişkenlere 0 koyar: `a·x_j + b` yaprağı `b` sabitine döner. -/
def zeroVars (Z : ℕ → Prop) [DecidablePred Z] : Formula K → Formula K
  | leaf j a b => if Z j then const b else leaf j a b
  | const c => const c
  | add α β L R => add α β (L.zeroVars Z) (R.zeroVars Z)
  | mul α β L R => mul α β (L.zeroVars Z) (R.zeroVars Z)

theorem reads_zeroVars_le (Z : ℕ → Prop) [DecidablePred Z] (i : ℕ) :
    ∀ F : Formula K, (F.zeroVars Z).reads i ≤ F.reads i
  | leaf j a b => by
      unfold zeroVars
      split_ifs <;> simp [reads]
  | const c => le_rfl
  | add α β L R => Nat.add_le_add (reads_zeroVars_le Z i L) (reads_zeroVars_le Z i R)
  | mul α β L R => Nat.add_le_add (reads_zeroVars_le Z i L) (reads_zeroVars_le Z i R)

theorem subs_zeroVars (Z : ℕ → Prop) [DecidablePred Z] :
    ∀ F : Formula K, (F.zeroVars Z).subs = F.subs.map (zeroVars Z)
  | leaf j a b => by
      simp only [subs, List.map_cons, List.map_nil]
      unfold zeroVars
      split_ifs <;> rfl
  | const c => rfl
  | add α β L R => by
      simp [zeroVars, subs, subs_zeroVars Z L, subs_zeroVars Z R]
  | mul α β L R => by
      simp [zeroVars, subs, subs_zeroVars Z L, subs_zeroVars Z R]

theorem properSubs_zeroVars (Z : ℕ → Prop) [DecidablePred Z] :
    ∀ F : Formula K, (F.zeroVars Z).properSubs = F.properSubs.map (zeroVars Z)
  | leaf j a b => by
      unfold zeroVars
      split_ifs <;> rfl
  | const c => rfl
  | add α β L R => by simp [zeroVars, properSubs, subs_zeroVars]
  | mul α β L R => by simp [zeroVars, properSubs, subs_zeroVars]

/-- Değişkenleri `σ` kadar kaydırır: `a·x_j + b` ↦ `a·x_j + (a·σ_j + b)`. -/
def shift [Mul K] [Add K] (σ : ℕ → K) : Formula K → Formula K
  | leaf j a b => leaf j a (a * σ j + b)
  | const c => const c
  | add α β L R => add α β (L.shift σ) (R.shift σ)
  | mul α β L R => mul α β (L.shift σ) (R.shift σ)

theorem reads_shift [Mul K] [Add K] (σ : ℕ → K) (i : ℕ) :
    ∀ F : Formula K, (F.shift σ).reads i = F.reads i
  | leaf j a b => rfl
  | const c => rfl
  | add α β L R => by simp [shift, reads, reads_shift σ i L, reads_shift σ i R]
  | mul α β L R => by simp [shift, reads, reads_shift σ i L, reads_shift σ i R]

theorem subs_shift [Mul K] [Add K] (σ : ℕ → K) :
    ∀ F : Formula K, (F.shift σ).subs = F.subs.map (shift σ)
  | leaf j a b => rfl
  | const c => rfl
  | add α β L R => by simp [shift, subs, subs_shift σ L, subs_shift σ R]
  | mul α β L R => by simp [shift, subs, subs_shift σ L, subs_shift σ R]

theorem properSubs_shift [Mul K] [Add K] (σ : ℕ → K) :
    ∀ F : Formula K, (F.shift σ).properSubs = F.properSubs.map (shift σ)
  | leaf j a b => rfl
  | const c => rfl
  | add α β L R => by simp [shift, properSubs, subs_shift]
  | mul α β L R => by simp [shift, properSubs, subs_shift]

end Data

section Poly

variable {K : Type*} [Field K]

open MvPolynomial

/-- Formülün hesapladığı polinom. -/
noncomputable def toPoly : Formula K → MvPolynomial ℕ K
  | leaf i a b => C a * X i + C b
  | const c => C c
  | add α β L R => C α * (L.toPoly + R.toPoly) + C β
  | mul α β L R => C α * (L.toPoly * R.toPoly) + C β

/-- NX hipotezi: kök dışındaki her alt formülün 0'daki değeri sıfırdan farklıdır. -/
def NonzeroAtZero (F : Formula K) : Prop :=
  ∀ G ∈ F.properSubs, constantCoeff G.toPoly ≠ 0

/-- **Değişken başına derece okuma sayısını aşmaz.** -/
theorem degreeOf_toPoly_le (i : ℕ) : ∀ F : Formula K, F.toPoly.degreeOf i ≤ F.reads i
  | leaf j a b => by
      simp only [toPoly, reads]
      refine le_trans (degreeOf_add_le _ _ _) ?_
      rw [degreeOf_C, max_le_iff]
      refine ⟨?_, Nat.zero_le _⟩
      refine le_trans (degreeOf_C_mul_le _ _ _) ?_
      rw [degreeOf_X]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
  | const c => by simp [toPoly, reads, degreeOf_C]
  | add α β L R => by
      have hL := degreeOf_toPoly_le i L
      have hR := degreeOf_toPoly_le i R
      simp only [toPoly, reads]
      refine le_trans (degreeOf_add_le _ _ _) ?_
      rw [degreeOf_C, max_le_iff]
      refine ⟨?_, Nat.zero_le _⟩
      refine le_trans (degreeOf_C_mul_le _ _ _) ?_
      refine le_trans (degreeOf_add_le _ _ _) ?_
      exact max_le (le_trans hL (Nat.le_add_right _ _)) (le_trans hR (Nat.le_add_left _ _))
  | mul α β L R => by
      have hL := degreeOf_toPoly_le i L
      have hR := degreeOf_toPoly_le i R
      simp only [toPoly, reads]
      refine le_trans (degreeOf_add_le _ _ _) ?_
      rw [degreeOf_C, max_le_iff]
      refine ⟨?_, Nat.zero_le _⟩
      refine le_trans (degreeOf_C_mul_le _ _ _) ?_
      exact le_trans (degreeOf_mul_le _ _ _) (Nat.add_le_add hL hR)

/-- Read-k formülün her değişkendeki derecesi en çok k'dir. -/
theorem degreeOf_le_of_readK {k : ℕ} {F : Formula K} (h : F.ReadK k) (i : ℕ) :
    F.toPoly.degreeOf i ≤ k :=
  le_trans (degreeOf_toPoly_le i F) (h i)

/-- Sıfırlama, polinomda `x_j ← 0` (j ∈ Z) yerine koymasıdır. -/
theorem toPoly_zeroVars (Z : ℕ → Prop) [DecidablePred Z] :
    ∀ F : Formula K,
      (F.zeroVars Z).toPoly = aeval (fun j => if Z j then (0 : MvPolynomial ℕ K) else X j) F.toPoly
  | leaf j a b => by
      unfold zeroVars
      split_ifs with h <;> simp [toPoly, h, MvPolynomial.algebraMap_eq]
  | const c => by simp [zeroVars, toPoly, MvPolynomial.algebraMap_eq]
  | add α β L R => by
      simp [zeroVars, toPoly, toPoly_zeroVars Z L, toPoly_zeroVars Z R]
  | mul α β L R => by
      simp [zeroVars, toPoly, toPoly_zeroVars Z L, toPoly_zeroVars Z R]

/-- Sıfırlama, bir formülün 0'daki değerini değiştirmez. -/
theorem constantCoeff_zeroVars (Z : ℕ → Prop) [DecidablePred Z] :
    ∀ F : Formula K, constantCoeff (F.zeroVars Z).toPoly = constantCoeff F.toPoly
  | leaf j a b => by
      unfold zeroVars
      split_ifs <;> simp [toPoly]
  | const c => rfl
  | add α β L R => by
      simp [zeroVars, toPoly, constantCoeff_zeroVars Z L, constantCoeff_zeroVars Z R]
  | mul α β L R => by
      simp [zeroVars, toPoly, constantCoeff_zeroVars Z L, constantCoeff_zeroVars Z R]

/-- **Sıfırlama NX hipotezini korur** (NX-081 PIT algoritmasındaki en küçük destek adımı). -/
theorem NonzeroAtZero.zeroVars {F : Formula K} (h : F.NonzeroAtZero)
    (Z : ℕ → Prop) [DecidablePred Z] : (F.zeroVars Z).NonzeroAtZero := by
  intro G hG
  rw [properSubs_zeroVars, List.mem_map] at hG
  obtain ⟨G₀, hG₀, rfl⟩ := hG
  rw [constantCoeff_zeroVars]
  exact h G₀ hG₀

/-- Kaydırma, polinomda `x_j ← x_j + σ_j` yerine koymasıdır. -/
theorem toPoly_shift (σ : ℕ → K) :
    ∀ F : Formula K,
      (F.shift σ).toPoly = aeval (fun j => (X j + C (σ j) : MvPolynomial ℕ K)) F.toPoly
  | leaf j a b => by
      simp only [shift, toPoly, map_add, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
      ring
  | const c => by simp [shift, toPoly, MvPolynomial.algebraMap_eq]
  | add α β L R => by
      simp [shift, toPoly, toPoly_shift σ L, toPoly_shift σ R]
  | mul α β L R => by
      simp [shift, toPoly, toPoly_shift σ L, toPoly_shift σ R]

/-- Kaydırılmış formülün 0'daki değeri, özgün formülün σ'daki değeridir. -/
theorem constantCoeff_shift (σ : ℕ → K) :
    ∀ F : Formula K, constantCoeff (F.shift σ).toPoly = eval σ F.toPoly
  | leaf j a b => by simp [shift, toPoly]
  | const c => by simp [shift, toPoly]
  | add α β L R => by
      simp [shift, toPoly, constantCoeff_shift σ L, constantCoeff_shift σ R]
  | mul α β L R => by
      simp [shift, toPoly, constantCoeff_shift σ L, constantCoeff_shift σ R]

/-- **Kaydırılmış formül NX hipotezini sağlar ⇔ kök dışındaki her alt formül σ'da sıfır
değil.** PIT algoritmasında σ tam olarak bu koşulu korumak için seçilir. -/
theorem nonzeroAtZero_shift_iff (σ : ℕ → K) (F : Formula K) :
    (F.shift σ).NonzeroAtZero ↔ ∀ G ∈ F.properSubs, eval σ G.toPoly ≠ 0 := by
  constructor
  · intro h G hG
    rw [← constantCoeff_shift]
    exact h _ (by rw [properSubs_shift]; exact List.mem_map_of_mem hG)
  · intro h G hG
    rw [properSubs_shift, List.mem_map] at hG
    obtain ⟨G₀, hG₀, rfl⟩ := hG
    rw [constantCoeff_shift]
    exact h G₀ hG₀

end Poly

section ReadK

variable {K : Type*}

/-- Sıfırlama read-k özelliğini korur. -/
theorem ReadK.zeroVars {k : ℕ} {F : Formula K} (h : F.ReadK k)
    (Z : ℕ → Prop) [DecidablePred Z] : (F.zeroVars Z).ReadK k :=
  fun i => le_trans (reads_zeroVars_le Z i F) (h i)

/-- Kaydırma read-k özelliğini korur. -/
theorem ReadK.shift [Mul K] [Add K] {k : ℕ} {F : Formula K} (h : F.ReadK k)
    (σ : ℕ → K) : (F.shift σ).ReadK k :=
  fun i => by rw [reads_shift]; exact h i

end ReadK

end Formula

end NexusPit
