import NexusPit.Cmplx4

/-!
NEXUS-PIT — madde 13: nihai teoremler (E).

Uygulanan algoritma `pitRun cm F` (sayaçlı); sonucu `pitDecide2 F`'dir (`pitRun_fst`).
Dört ayrı iddia:

1. **Doğruluk:** `pitDecide2 F = true ↔ F.toPoly = 0` (karakteristik 0 cisim).
2. **Sonlanma:** bütün tanımlar Lean'de yapısal özyineleme ve sonlu liste aramasıdır
   (`partial`, `decreasing_by sorry` yok); toplam fonksiyondur. Ayrı teorem gerekmez.
3. **İşlem sayısı (soyut cisim modeli, `unitCM`):** read-k formülde
   `≤ polyK k s = ∑_{k' ≤ k} C_{k'}·(s+1)^(NK k' + 5)`, `s` = düğüm sayısı.
4. **Bit karmaşıklığı (ℚ, `bitCM`):** `≤ bitK k s L`, `L = coefBits F`; girdi boyu
   `n = s + L` için `≤ C_k·(n+1)^(e_k)`.

Read-5 için ayrı teoremler. Üsler `NK k` kadardır (kule); "sabit k için polinom"dur ama
pratikte uygulanabilir değildir.

Modelde sayılmayanlar: liste kurma/gezme, kapanış değerlendirmesi, `varList`/`maxReads`
hesabı; RAM/Turing makinesi düzeyinde zaman teoremi YAZILMADI (bkz. `Cmplx3.lean`).
-/

namespace NexusPit

namespace Formula

open MvPolynomial

section Final

theorem maxReads_le_of_readK {K : Type*} {F : Formula K} {k : ℕ} (hk : F.ReadK k) :
    maxReads F ≤ k :=
  Finset.sup_le (fun i _ => hk i)

/-- Read-k sınıfı için işlem sayısı polinomu. -/
def polyK (k s : ℕ) : ℕ := ∑ k' ∈ Finset.range (k + 1), unitPoly k' s

theorem le_polyK {k k' : ℕ} (h : k' ≤ k) (s : ℕ) : unitPoly k' s ≤ polyK k s :=
  Finset.single_le_sum (f := fun k' => unitPoly k' s) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

/-- Tek `k` için bit sınırı terimi (`pitRun_bit_le`'nin sağ tarafı). -/
def bitTerm (k s L : ℕ) : ℕ :=
  unitPoly k s * (4 * (9 * L + s * ((s + 1) ^ 3 * (k + 1) + 1) + 5) + 1) ^ 2

/-- Read-k sınıfı için bit polinomu. -/
def bitK (k s L : ℕ) : ℕ := ∑ k' ∈ Finset.range (k + 1), bitTerm k' s L

theorem le_bitK {k k' : ℕ} (h : k' ≤ k) (s L : ℕ) : bitTerm k' s L ≤ bitK k s L :=
  Finset.single_le_sum (f := fun k' => bitTerm k' s L) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

/-- Girdi boyu (rasyonel katsayılı formül): düğüm sayısı + katsayı bitleri. -/
def inputSize (F : Formula ℚ) : ℕ := fsize F + coefBits F

/-- **Madde 13, soyut cisim modeli (read-k, sabit k).** Uygulanan algoritmanın sonucu
`pitDecide2`'dir, doğrudur ve cisim işlemi sayısı `polyK k s` ile sınırlıdır. -/
theorem pit_readK_ops {K : Type*} [Field K] [DecidableEq K] [CharZero K] (k : ℕ)
    (F : Formula K) (hk : F.ReadK k) :
    (pitRun (unitCM K) F).fst = pitDecide2 F ∧ (pitDecide2 F = true ↔ F.toPoly = 0) ∧
      (pitRun (unitCM K) F).snd ≤ polyK k (fsize F) :=
  ⟨pitRun_fst _ F, pitDecide2_correct F,
    le_trans (pitRun_unit_poly F) (le_polyK (maxReads_le_of_readK hk) _)⟩

theorem polyK_le (k s : ℕ) :
    polyK k s ≤ (∑ k' ∈ Finset.range (k + 1), (k' + 25 + 5 * NK k' * (k' + 1) ^ NK k')) *
      (s + 1) ^ (∑ k' ∈ Finset.range (k + 1), (NK k' + 5)) := by
  unfold polyK unitPoly
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k' hk'
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by omega)
  exact Finset.single_le_sum (f := fun k' => NK k' + 5) (fun _ _ => Nat.zero_le _) hk'

/-- **Polinom biçimi (soyut model).** Her sabit `k` için `C, e` vardır:
read-k her formülde işlem sayısı `≤ C·(s+1)^e`. -/
theorem pit_readK_ops_poly {K : Type*} [Field K] [DecidableEq K] [CharZero K] (k : ℕ) :
    ∃ C e : ℕ, ∀ F : Formula K, F.ReadK k → (pitRun (unitCM K) F).snd ≤ C * (fsize F + 1) ^ e :=
  ⟨_, _, fun F hk => le_trans (pit_readK_ops k F hk).2.2 (polyK_le k (fsize F))⟩

theorem inner_le (s L n k : ℕ) (hs : s ≤ n) (hL : L ≤ n) :
    4 * (9 * L + s * ((s + 1) ^ 3 * (k + 1) + 1) + 5) + 1 ≤ (4 * k + 65) * (n + 1) ^ 4 := by
  have h1 : (s + 1) ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : s * ((s + 1) ^ 3 * (k + 1) + 1) ≤ (n + 1) * ((n + 1) ^ 3 * (k + 1) + 1) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) 1)
  have h3 : (n + 1) * ((n + 1) ^ 3 * (k + 1) + 1) = (n + 1) ^ 4 * k + (n + 1) ^ 4 + (n + 1) := by
    ring
  have h4 : n + 1 ≤ (n + 1) ^ 4 := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

theorem bitTerm_le (k s L n : ℕ) (hs : s ≤ n) (hL : L ≤ n) :
    bitTerm k s L ≤ (k + 25 + 5 * NK k * (k + 1) ^ NK k) * (4 * k + 65) ^ 2 *
      (n + 1) ^ (NK k + 13) := by
  unfold bitTerm unitPoly
  have h1 : (s + 1) ^ (NK k + 5) ≤ (n + 1) ^ (NK k + 5) := Nat.pow_le_pow_left (by omega) _
  have h2 := Nat.pow_le_pow_left (inner_le s L n k hs hL) 2
  calc (k + 25 + 5 * NK k * (k + 1) ^ NK k) * (s + 1) ^ (NK k + 5) *
        (4 * (9 * L + s * ((s + 1) ^ 3 * (k + 1) + 1) + 5) + 1) ^ 2
      ≤ (k + 25 + 5 * NK k * (k + 1) ^ NK k) * (n + 1) ^ (NK k + 5) *
        ((4 * k + 65) * (n + 1) ^ 4) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = _ := by ring

theorem bitK_le (k s L n : ℕ) (hs : s ≤ n) (hL : L ≤ n) :
    bitK k s L ≤ (∑ k' ∈ Finset.range (k + 1),
      (k' + 25 + 5 * NK k' * (k' + 1) ^ NK k') * (4 * k' + 65) ^ 2) *
      (n + 1) ^ (∑ k' ∈ Finset.range (k + 1), (NK k' + 13)) := by
  unfold bitK
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k' hk'
  refine le_trans (bitTerm_le k' s L n hs hL) (Nat.mul_le_mul_left _ ?_)
  apply Nat.pow_le_pow_right (by omega)
  exact Finset.single_le_sum (f := fun k' => NK k' + 13) (fun _ _ => Nat.zero_le _) hk'

/-- **Madde 13, rasyonel girdiler (read-k, sabit k).** Uygulanan algoritmanın sonucu
`pitDecide2`'dir, doğrudur ve toplam bit bedeli `bitK k s L` ile sınırlıdır. -/
theorem pit_readK_bits (k : ℕ) (F : Formula ℚ) (hk : F.ReadK k) :
    (pitRun bitCM F).fst = pitDecide2 F ∧ (pitDecide2 F = true ↔ F.toPoly = 0) ∧
      (pitRun bitCM F).snd ≤ bitK k (fsize F) (coefBits F) :=
  ⟨pitRun_fst _ F, pitDecide2_correct F,
    le_trans (pitRun_bit_le F) (le_bitK (maxReads_le_of_readK hk) _ _)⟩

/-- **Polinom biçimi (bit modeli).** Her sabit `k` için `C, e` vardır: read-k her rasyonel
formülde toplam bit bedeli `≤ C·(n+1)^e`, `n = inputSize F`. -/
theorem pit_readK_bits_poly (k : ℕ) :
    ∃ C e : ℕ, ∀ F : Formula ℚ, F.ReadK k → (pitRun bitCM F).snd ≤ C * (inputSize F + 1) ^ e :=
  ⟨_, _, fun F hk => le_trans (pit_readK_bits k F hk).2.2
    (bitK_le k _ _ _ (by unfold inputSize; omega) (by unfold inputSize; omega))⟩

/-- **Read-5, soyut cisim modeli.** -/
theorem pit_read5_ops {K : Type*} [Field K] [DecidableEq K] [CharZero K] (F : Formula K)
    (h5 : F.ReadK 5) :
    (pitRun (unitCM K) F).fst = pitDecide2 F ∧ (pitDecide2 F = true ↔ F.toPoly = 0) ∧
      (pitRun (unitCM K) F).snd ≤ polyK 5 (fsize F) :=
  pit_readK_ops 5 F h5

/-- **Read-5, rasyonel girdiler.** -/
theorem pit_read5_bits (F : Formula ℚ) (h5 : F.ReadK 5) :
    (pitRun bitCM F).fst = pitDecide2 F ∧ (pitDecide2 F = true ↔ F.toPoly = 0) ∧
      (pitRun bitCM F).snd ≤ bitK 5 (fsize F) (coefBits F) :=
  pit_readK_bits 5 F h5

theorem pit_read5_ops_poly {K : Type*} [Field K] [DecidableEq K] [CharZero K] :
    ∃ C e : ℕ, ∀ F : Formula K, F.ReadK 5 → (pitRun (unitCM K) F).snd ≤ C * (fsize F + 1) ^ e :=
  pit_readK_ops_poly 5

theorem pit_read5_bits_poly :
    ∃ C e : ℕ, ∀ F : Formula ℚ, F.ReadK 5 → (pitRun bitCM F).snd ≤ C * (inputSize F + 1) ^ e :=
  pit_readK_bits_poly 5

end Final

end Formula

end NexusPit
