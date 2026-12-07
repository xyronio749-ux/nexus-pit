import NexusPit.Formula
import NexusPit.SideRoot
import NexusPit.Restrict
import NexusPit.Item11
import NexusPit.PIT3
import NexusPit.Cmplx2

/-!
NEXUS-PIT — tanımların sağlama örneği.

`F = (x₀+1)(x₁+1) + [−((x₀+1) + (x₁+1)) + 1]` read-2 bir formüldür; kök dışındaki bütün
alt formüllerinin 0'daki değeri sıfırdan farklıdır ve polinomu `x₀ x₁`'dir. Yani iki
değişkenin çarpımına bölünür (NX'teki n = 2 örneği).

`exampleXY_side_subtree_select`: madde 8'in read-k biçiminin hipotezleri bu örnekte sağlanır
(teorem boş yere doğru değildir).

`exampleXY_restrictSym`: madde 9 sağlaması; `x₁` simgesel sabit `y₁` olunca polinom `x₀ · y₁`.

`exampleXY_hardness`: madde 11'in hipotezleri bu örnekte `n = 2` ile sağlanır (teorem boş yere
doğru değildir).
-/

namespace NexusPit

open MvPolynomial Formula

/-- `(x₀+1)(x₁+1) + [−((x₀+1) + (x₁+1)) + 1]`. -/
def exampleXY : Formula ℚ :=
  .add 1 0 (.mul 1 0 (.leaf 0 1 1) (.leaf 1 1 1)) (.add (-1) 1 (.leaf 0 1 1) (.leaf 1 1 1))

theorem exampleXY_toPoly : exampleXY.toPoly = X 0 * X 1 := by
  simp [exampleXY, toPoly]
  ring

theorem exampleXY_readK : exampleXY.ReadK 2 := by
  intro i
  simp only [exampleXY, reads]
  split_ifs <;> omega

theorem exampleXY_nonzeroAtZero : exampleXY.NonzeroAtZero := by
  intro G hG
  simp only [exampleXY, properSubs, subs, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [toPoly]

theorem exampleXY_reads_pos : ∀ x ∈ ({0, 1} : Finset ℕ), 0 < exampleXY.reads x := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [exampleXY, reads]

/-- Madde 8'in read-k biçimi örneğe uygulanır. -/
theorem exampleXY_side_subtree_select :
    ∃ P : ℕ → List Bool, ∃ I ⊆ ({0, 1} : Finset ℕ),
      ({0, 1} : Finset ℕ).card ≤ towerE 2 ((2 * 2 + 1) * I.card) ∧
      (∀ t < 2, Set.InjOn (fun x => lcp (exampleXY.leafEnum t x) (P t)) I) ∧
      ∀ c, ¬ OnSpine 2 P c → ∀ G, exampleXY.subAt c = some G →
        ((G.leafList.map Prod.snd).toFinset ∩ I).card ≤ 1 ∧ (G.toPoly.vars ∩ I).card ≤ 1 :=
  side_subtree_select_readK exampleXY 2 exampleXY_readK _ exampleXY_reads_pos

/-- Madde 9 sağlaması: `x₁`'i simgesel sabit yapınca polinom `x₀ · y₁` olur. -/
theorem exampleXY_restrictSym :
    (exampleXY.restrictSym (· = 0)).toPoly = X 0 * C (symEmbed (X 1 : MvPolynomial ℕ ℚ)) := by
  rw [restrictSym, toPoly_restrict, exampleXY_toPoly]
  simp [restrictHom]

/-- Kısıtlanmış örnek NX hipotezini sağlar ve sıfır değildir. -/
theorem exampleXY_restrictSym_nonzeroAtZero :
    (exampleXY.restrictSym (· = 0)).NonzeroAtZero ∧ (exampleXY.restrictSym (· = 0)).toPoly ≠ 0 :=
  ⟨exampleXY_nonzeroAtZero.restrictSym _, fun h => by
    have h0 := (toPoly_restrictSym_eq_zero_iff _ _).mp h
    rw [exampleXY_toPoly] at h0
    exact mul_ne_zero (X_ne_zero 0) (X_ne_zero 1) h0⟩

/-- Madde 11'in hipotezleri örnekte sağlanır: read-2, sıfır değil, NX hipotezi, `x₀x₁ ∣ p`. -/
theorem exampleXY_hardness : 2 < Formula.NK 2 :=
  Formula.representation_hardness exampleXY 2 2 exampleXY_readK
    (by rw [exampleXY_toPoly]; exact mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
    exampleXY_nonzeroAtZero
    (by rw [exampleXY_toPoly]; simp [Finset.prod_range_succ])

/-- Madde 12 sağlaması: algoritma örnekte "sıfır değil" der (doğruluk teoreminden). -/
theorem exampleXY_pit : Formula.pitDecide exampleXY = false := by
  rw [Bool.eq_false_iff]
  intro h
  have h0 := (Formula.pitDecide_correct exampleXY).mp h
  rw [exampleXY_toPoly] at h0
  exact mul_ne_zero (X_ne_zero 0) (X_ne_zero 1) h0

/-- Madde 13 sağlaması: yeni algoritma da örnekte "sıfır değil" der (doğruluk teoreminden). -/
theorem exampleXY_pit2 : Formula.pitDecide2 exampleXY = false := by
  rw [Bool.eq_false_iff]
  intro h
  have h0 := (Formula.pitDecide2_correct exampleXY).mp h
  rw [exampleXY_toPoly] at h0
  exact mul_ne_zero (X_ne_zero 0) (X_ne_zero 1) h0

end NexusPit
