import NexusPit.PIT3
import Mathlib.Data.Nat.Choose.Bounds

/-!
NEXUS-PIT — madde 13 (1): sınırlı destekli vuruş kümesi (A) ve doygun `N_eff` (B).

* `vecs1`, `ptN`, `hitList2`: değerleri `{1..k}` olan, desteği `V`'nin `j < N` uzunluklu bir
  alt listesi olan noktalar, doğrudan üretilir (`(k+1)^n` ızgarası kurulmaz).
* `mem_hitList2`: gereken her nokta listededir. `le_of_mem_hitList2`: koordinatlar `≤ k`.
* `length_hitList2`: uzunluk tam olarak `∑_{j<N} C(n,j) k^j`;
  `length_hitList2_le`: `≤ N · ((n+1)(k+1))^N`.
* `satNKC`: `NK k`'yı kurmadan `min (NK k) c`'yi doygun toplama/çarpma/üs ile hesaplar
  (`satNK_eq`); yineleme sayısı `≤ (k + 6)·c` (`satNK_steps_le`), her ara değer `≤ c`.
* `neff k n = min (NK k) (n+1)`; `j ≤ n` için `j < neff k n ↔ j < NK k`.
-/

namespace NexusPit

namespace Formula

section HitList2

/-- `{1, …, k}` değerli, uzunluğu `t` olan bütün listeler. -/
def vecs1 (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | t + 1 => (List.range k).flatMap (fun a => (vecs1 k t).map ((a + 1) :: ·))

/-- `T` konumlarında `vs` değerleri, başka yerde 0 (doğal sayı değerli nokta). -/
def ptN : List ℕ → List ℕ → ℕ → ℕ
  | i :: T, v :: vs, j => if j = i then v else ptN T vs j
  | _, _, _ => 0

/-- **Sınırlı destekli vuruş listesi.** `j < N` için `V`'nin `j` elemanlı alt listeleri
üzerinde `{1..k}` değerli noktalar. -/
def hitList2 (k N : ℕ) (V : List ℕ) : List (ℕ → ℕ) :=
  (List.range N).flatMap
    (fun j => (V.sublistsLen j).flatMap (fun T => (vecs1 k j).map (ptN T)))

theorem length_vecs1 (k : ℕ) : ∀ t, (vecs1 k t).length = k ^ t
  | 0 => by simp [vecs1]
  | t + 1 => by
      rw [vecs1, List.length_flatMap]
      simp only [List.length_map, length_vecs1 k t, List.map_const', List.length_range,
        List.sum_replicate, smul_eq_mul, pow_succ, Nat.mul_comm]

theorem mem_vecs1 (k : ℕ) : ∀ (t : ℕ) (vs : List ℕ), vs.length = t →
    (∀ v ∈ vs, 1 ≤ v ∧ v ≤ k) → vs ∈ vecs1 k t
  | 0, vs, h, _ => by
      rw [List.length_eq_zero_iff] at h
      simp [vecs1, h]
  | t + 1, vs, h, hv => by
      obtain ⟨v, vs', rfl⟩ := List.exists_cons_of_length_eq_add_one h
      simp only [vecs1, List.mem_flatMap, List.mem_range, List.mem_map]
      obtain ⟨h1, h2⟩ := hv v List.mem_cons_self
      refine ⟨v - 1, by omega, vs', mem_vecs1 k t vs' (by simpa using h)
        (fun w hw => hv w (List.mem_cons_of_mem _ hw)), ?_⟩
      rw [Nat.sub_add_cancel h1]

theorem le_of_mem_vecs1 (k : ℕ) : ∀ (t : ℕ) (vs : List ℕ), vs ∈ vecs1 k t → ∀ v ∈ vs, v ≤ k
  | 0, vs, h, v, hv => by
      simp only [vecs1, List.mem_singleton] at h
      subst h
      simp at hv
  | t + 1, vs, h, v, hv => by
      simp only [vecs1, List.mem_flatMap, List.mem_range, List.mem_map] at h
      obtain ⟨a, ha, vs', hvs', rfl⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv'
      · omega
      · exact le_of_mem_vecs1 k t vs' hvs' v hv'

theorem ptN_map (f : ℕ → ℕ) (j : ℕ) : ∀ T : List ℕ,
    ptN T (T.map f) j = if j ∈ T then f j else 0
  | [] => by simp [ptN]
  | i :: T => by
      simp only [List.map_cons, ptN, List.mem_cons]
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ↓reduceIte, false_or]
        exact ptN_map f j T

theorem ptN_le (k j : ℕ) : ∀ (T vs : List ℕ), (∀ v ∈ vs, v ≤ k) → ptN T vs j ≤ k
  | i :: T, v :: vs, h => by
      simp only [ptN]
      split_ifs
      · exact h v List.mem_cons_self
      · exact ptN_le k j T vs (fun w hw => h w (List.mem_cons_of_mem _ hw))
  | [], _, _ => by simp [ptN]
  | _ :: _, [], _ => by simp [ptN]

/-- Listedeki her noktanın koordinatları `≤ k`. -/
theorem le_of_mem_hitList2 {k N : ℕ} {V : List ℕ} {h : ℕ → ℕ} (hh : h ∈ hitList2 k N V)
    (j : ℕ) : h j ≤ k := by
  simp only [hitList2, List.mem_flatMap, List.mem_range, List.mem_map] at hh
  obtain ⟨t, _, T, _, vs, hvs, rfl⟩ := hh
  exact ptN_le k j T vs (le_of_mem_vecs1 k t vs hvs)

/-- **Tamlık (A).** Koordinatları `≤ k`, desteği `V` içinde ve destek boyu `< N` olan her nokta
listededir. -/
theorem mem_hitList2 (k N : ℕ) (V : List ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ k)
    (hsupp : ∀ i, f i ≠ 0 → i ∈ V) (hcard : (V.filter (fun i => f i ≠ 0)).length < N) :
    f ∈ hitList2 k N V := by
  set T := V.filter (fun i => f i ≠ 0) with hT
  have hpt : ptN T (T.map f) = f := by
    funext j
    rw [ptN_map]
    by_cases hj : j ∈ T
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      by_contra hne
      apply hj
      rw [hT, List.mem_filter]
      exact ⟨hsupp j (Ne.symm hne), by simpa using Ne.symm hne⟩
  simp only [hitList2, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_sublistsLen]
  refine ⟨T.length, hcard, T, ⟨List.filter_sublist, rfl⟩, T.map f,
    mem_vecs1 k _ _ (by simp) ?_, hpt⟩
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  have := (List.mem_filter.mp hi).2
  exact ⟨Nat.one_le_iff_ne_zero.mpr (by simpa using this), hf i⟩

theorem length_layer (k j : ℕ) (V : List ℕ) :
    ((V.sublistsLen j).flatMap (fun T => (vecs1 k j).map (ptN T))).length =
      V.length.choose j * k ^ j := by
  rw [List.length_flatMap]
  simp only [List.length_map, length_vecs1, List.map_const', List.sum_replicate,
    List.length_sublistsLen, smul_eq_mul]

/-- **Sayım (A).** `|hitList2 k N V| = ∑_{j<N} C(n,j) k^j`, `n = |V|`. -/
theorem length_hitList2 (k N : ℕ) (V : List ℕ) :
    (hitList2 k N V).length = ∑ j ∈ Finset.range N, V.length.choose j * k ^ j := by
  induction N with
  | zero => simp [hitList2]
  | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, ← length_layer]
      simp only [hitList2, List.range_succ, List.flatMap_append, List.length_append]
      simp

/-- **Polinom sınır (A).** `|hitList2 k N V| ≤ N · ((n+1)(k+1))^N`. -/
theorem length_hitList2_le (k N : ℕ) (V : List ℕ) :
    (hitList2 k N V).length ≤ N * ((V.length + 1) * (k + 1)) ^ N := by
  rw [length_hitList2]
  calc ∑ j ∈ Finset.range N, V.length.choose j * k ^ j
      ≤ ∑ _j ∈ Finset.range N, ((V.length + 1) * (k + 1)) ^ N := by
        apply Finset.sum_le_sum
        intro j hj
        have hjN : j ≤ N := le_of_lt (Finset.mem_range.mp hj)
        calc V.length.choose j * k ^ j ≤ V.length ^ j * k ^ j :=
              Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
          _ = (V.length * k) ^ j := (Nat.mul_pow _ _ _).symm
          _ ≤ ((V.length + 1) * (k + 1)) ^ j :=
              Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) _
          _ ≤ ((V.length + 1) * (k + 1)) ^ N :=
              Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hjN
    _ = N * ((V.length + 1) * (k + 1)) ^ N := by simp

end HitList2

section Sat

/-- Doygun toplama. -/
def satAdd (c a b : ℕ) : ℕ := min (a + b) c

/-- Doygun çarpma. -/
def satMul (c a b : ℕ) : ℕ := min (a * b) c

theorem min_add_min (a b c : ℕ) : min (min a c + min b c) c = min (a + b) c := by
  omega

theorem min_mul_min (a b c : ℕ) : min (min a c * min b c) c = min (a * b) c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  by_cases hac : a ≤ c
  · by_cases hbc : b ≤ c
    · rw [min_eq_left hac, min_eq_left hbc]
    · push Not at hbc
      rw [min_eq_left hac, min_eq_right hbc.le]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · have h1 : c ≤ a * c := Nat.le_mul_of_pos_left c ha
        have h2 : c ≤ a * b := le_trans hbc.le (Nat.le_mul_of_pos_left b ha)
        rw [min_eq_right h1, min_eq_right h2]
  · push Not at hac
    rw [min_eq_right hac.le]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · have h1 : c ≤ c * min b c := Nat.le_mul_of_pos_right c (lt_min hb hc)
      have h2 : c ≤ a * b := le_trans hac.le (Nat.le_mul_of_pos_right a hb)
      rw [min_eq_right h1, min_eq_right h2]

/-- Doygun üs, yineleme sayısıyla birlikte: tam olarak `e` yineleme. -/
def satPowC (c a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (min 1 c, 0)
  | e + 1 => (min ((satPowC c a e).fst * a) c, (satPowC c a e).snd + 1)

/-- Doygun üs. -/
def satPow (c a e : ℕ) : ℕ := (satPowC c a e).fst

theorem satPowC_snd (c a : ℕ) : ∀ e, (satPowC c a e).snd = e
  | 0 => rfl
  | e + 1 => by simp [satPowC, satPowC_snd c a e]

theorem satPow_le (c a e : ℕ) : satPow c a e ≤ c := by
  cases e <;> simp [satPow, satPowC]

theorem satPow_eq (c a : ℕ) : ∀ e, satPow c (min a c) e = min (a ^ e) c
  | 0 => by simp [satPow, satPowC]
  | e + 1 => by
      have ih := satPow_eq c a e
      simp only [satPow] at ih ⊢
      rw [satPowC, ih, pow_succ]
      exact min_mul_min _ _ _

/-- Üs da doygun verilse bile sonuç doğrudur. -/
theorem satPow_sat (c a e : ℕ) : satPow c (min a c) (min e c) = min (a ^ e) c := by
  rw [satPow_eq]
  rcases le_total e c with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    rcases Nat.lt_or_ge a 2 with ha | ha
    · interval_cases a
      · rcases Nat.eq_zero_or_pos c with rfl | hc
        · simp
        · rw [zero_pow (by omega), zero_pow (by omega)]
      · simp
    · have h1 : c ≤ a ^ c := le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left ha c)
      have h2 : a ^ c ≤ a ^ e := Nat.pow_le_pow_right (by omega) h
      rw [min_eq_right h1, min_eq_right (le_trans h1 h2)]

/-- Doygun kule, yineleme sayısıyla. -/
def satTowerC (c : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (n, 0)
  | r + 1, n =>
      ((satPowC c (min 2 c) (satTowerC c r n).fst).fst,
        (satTowerC c r n).snd + (satPowC c (min 2 c) (satTowerC c r n).fst).snd)

theorem satTowerC_fst (c n : ℕ) : ∀ r, (satTowerC c r (min n c)).fst = min (towerE r n) c
  | 0 => rfl
  | r + 1 => by
      have ih := satTowerC_fst c n r
      have := satPow_sat c 2 (towerE r n)
      simp only [satPow] at this
      simp only [satTowerC, ih, this, towerE]

theorem satTowerC_fst_le (c n : ℕ) (hn : n ≤ c) : ∀ r, (satTowerC c r n).fst ≤ c
  | 0 => hn
  | _ + 1 => satPow_le c _ _

theorem satTowerC_snd_le (c n : ℕ) (hn : n ≤ c) : ∀ r, (satTowerC c r n).snd ≤ r * c
  | 0 => by simp [satTowerC]
  | r + 1 => by
      have ih := satTowerC_snd_le c n hn r
      have h1 := satTowerC_fst_le c n hn r
      simp only [satTowerC, satPowC_snd]
      rw [Nat.succ_mul]
      omega

/-- Doygun zincir sınırı (`chainBound`), yineleme sayısıyla. -/
def satChainC (c r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | L + 1 => (min (r * (satChainC c r L).fst + 1) c, (satChainC c r L).snd + 1)

theorem satChainC_snd (c r : ℕ) : ∀ L, (satChainC c r L).snd = L
  | 0 => rfl
  | L + 1 => by simp [satChainC, satChainC_snd c r L]

theorem satChainC_fst (c r : ℕ) : ∀ L, (satChainC c (min r c) L).fst = min (chainBound r L) c
  | 0 => by simp [satChainC, chainBound]
  | L + 1 => by
      have ih := satChainC_fst c r L
      have hm := min_mul_min r (chainBound r L) c
      simp only [satChainC, ih, chainBound]
      omega

theorem le_chainBound (r : ℕ) (hr : 1 ≤ r) : ∀ L, L ≤ chainBound r L
  | 0 => Nat.zero_le _
  | L + 1 => by
      have ih := le_chainBound r hr L
      have : chainBound r L ≤ r * chainBound r L := Nat.le_mul_of_pos_left _ hr
      rw [chainBound]
      omega

theorem satChainC_sat (c r L : ℕ) (hr : 1 ≤ r) :
    (satChainC c (min r c) (min L c)).fst = min (chainBound r L) c := by
  rw [satChainC_fst]
  rcases le_total L c with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have h1 := le_chainBound r hr c
    have h2 := le_chainBound r hr L
    rw [min_eq_right h1, min_eq_right (le_trans h h2)]

theorem card_colorT (k : ℕ) : Fintype.card (ColorT k) = ((2 ^ k) ^ k) ^ (2 ^ k) := by
  simp only [ColorT, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem one_le_card_colorT (k : ℕ) : 1 ≤ Fintype.card (ColorT k) :=
  Fintype.card_pos

/-- **`min (NK k) c`'nin doygun hesabı (B)**, toplam yineleme sayısıyla. `NK k` kurulmaz;
her ara değer `≤ c`'dir. -/
def satNKC (k c : ℕ) : ℕ × ℕ :=
  let kc := min k c
  let p2k := satPowC c (min 2 c) kc
  let p2kk := satPowC c p2k.fst kc
  let ck := satPowC c p2kk.fst p2k.fst
  let e1 := satMul c p2k.fst (min (k + 1) c)
  let b1 := satPowC c (min 2 c) e1
  let bnd := satMul c b1.fst b1.fst
  let L := satAdd c (satMul c ck.fst bnd) (min 1 c)
  let rN := satChainC c ck.fst L
  let p := satPowC c (min (k + 1) c) p2k.fst
  let inner := satMul c (min (k * k + 1) c) (satAdd c (satMul c p.fst rN.fst) (min (k * 2) c))
  let tw := satTowerC c k inner
  (satAdd c tw.fst (min 1 c),
    p2k.snd + p2kk.snd + ck.snd + b1.snd + rN.snd + p.snd + tw.snd)

/-- Doygun `NK`. -/
def satNK (k c : ℕ) : ℕ := (satNKC k c).fst

/-- **Doğruluk (B).** Doygun hesap `min (NK k) c`'ye eşittir. -/
theorem satNK_eq (k c : ℕ) : satNK k c = min (NK k) c := by
  have hp2k : (satPowC c (min 2 c) (min k c)).fst = min (2 ^ k) c := satPow_sat c 2 k
  have hp2kk : (satPowC c (min (2 ^ k) c) (min k c)).fst = min ((2 ^ k) ^ k) c :=
    satPow_sat c (2 ^ k) k
  have hck : (satPowC c (min ((2 ^ k) ^ k) c) (min (2 ^ k) c)).fst =
      min (((2 ^ k) ^ k) ^ (2 ^ k)) c := satPow_sat c _ _
  have he1 : satMul c (min (2 ^ k) c) (min (k + 1) c) = min (2 ^ k * (k + 1)) c :=
    min_mul_min _ _ _
  have hb1 : (satPowC c (min 2 c) (min (2 ^ k * (k + 1)) c)).fst =
      min (2 ^ (2 ^ k * (k + 1))) c := satPow_sat c 2 _
  have hbnd : satMul c (min (2 ^ (2 ^ k * (k + 1))) c) (min (2 ^ (2 ^ k * (k + 1))) c) =
      min (Bnd k) c := min_mul_min _ _ _
  have hcard := card_colorT k
  have hL : satAdd c (satMul c (min (((2 ^ k) ^ k) ^ (2 ^ k)) c) (min (Bnd k) c)) (min 1 c) =
      min (Fintype.card (ColorT k) * Bnd k + 1) c := by
    unfold satAdd satMul
    rw [min_mul_min, min_add_min, hcard]
  have hrN : (satChainC c (min (((2 ^ k) ^ k) ^ (2 ^ k)) c)
      (min (Fintype.card (ColorT k) * Bnd k + 1) c)).fst = min (ramseyN k) c := by
    rw [← hcard, satChainC_sat c _ _ (one_le_card_colorT k)]
    rfl
  have hp : (satPowC c (min (k + 1) c) (min (2 ^ k) c)).fst = min ((k + 1) ^ (2 ^ k)) c :=
    satPow_sat c _ _
  have hinner : satMul c (min (k * k + 1) c)
      (satAdd c (satMul c (min ((k + 1) ^ (2 ^ k)) c) (min (ramseyN k) c)) (min (k * 2) c)) =
      min ((k * k + 1) * ((k + 1) ^ (2 ^ k) * ramseyN k + k * 2)) c := by
    unfold satAdd satMul
    rw [min_mul_min ((k + 1) ^ 2 ^ k) (ramseyN k) c, min_add_min, min_mul_min]
  unfold satNK satNKC
  simp only
  rw [hp2k, hp2kk, hck, he1, hb1, hbnd, hL, hrN, hp, hinner, satTowerC_fst]
  unfold satAdd NK
  exact min_add_min _ _ _

theorem steps_aux (k c a b d e x : ℕ) (ha : a ≤ c) (hb : b ≤ c) (hd : d ≤ c) (he : e ≤ c)
    (hx : x ≤ c) : min k c + min k c + a + b + d + e + (satTowerC c k x).snd ≤ (k + 6) * c := by
  have := satTowerC_snd_le c x hx k
  have h1 : min k c ≤ c := min_le_right _ _
  rw [Nat.add_mul]
  omega

/-- **Maliyet (B).** Toplam yineleme sayısı `≤ (k + 6)·c`. -/
theorem satNK_steps_le (k c : ℕ) : (satNKC k c).snd ≤ (k + 6) * c := by
  unfold satNKC
  simp only [satPowC_snd, satChainC_snd]
  apply steps_aux
  · exact satPow_le _ _ _
  · exact min_le_right _ _
  · exact min_le_right _ _
  · exact satPow_le _ _ _
  · exact min_le_right _ _

/-- `N_eff(k, n) = min (NK k) (n+1)`, `NK k` kurulmadan. -/
def neff (k n : ℕ) : ℕ := satNK k (n + 1)

theorem neff_eq (k n : ℕ) : neff k n = min (NK k) (n + 1) := satNK_eq k (n + 1)

/-- **Aynı karşılaştırma (B).** `j ≤ n` için `j < neff k n ↔ j < NK k`. -/
theorem lt_neff_iff {k n j : ℕ} (hj : j ≤ n) : j < neff k n ↔ j < NK k := by
  rw [neff_eq]
  omega

theorem neff_le (k n : ℕ) : neff k n ≤ NK k := by
  rw [neff_eq]
  exact min_le_left _ _

theorem one_le_neff (k n : ℕ) : 1 ≤ neff k n := by
  rw [neff_eq]
  have : 1 ≤ NK k := by unfold NK; omega
  omega

end Sat

end Formula

end NexusPit
