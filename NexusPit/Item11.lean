import NexusPit.Construct4
import NexusPit.Ramsey

/-!
NEXUS-PIT — NX-092 madde 11: genel temsil zorluğu teoremi.

* `reads_pos_of_X_dvd`: `x ∣ p ≠ 0` ise `x` formülde okunur.
* `EndNode`, `endNode_unique`, `card_endVars_le`: omurga uçlarının alt ağaçlarındaki seçilmiş
  değişkenler en çok `2k` tanedir (madde 10.1).
* `representation_hardness`: `F` read-k, `F ≢ 0`, NX hipotezi, `x_0 ⋯ x_{n-1} ∣ F` ⇒ `n < NK k`.
  `NK k` yalnız `k`'ye bağlı, açık ve hesaplanabilir bir sabittir.
* `representation_hardness_read5`: Read-5 hâli.
-/

namespace NexusPit

namespace Formula

open MvPolynomial

section Appear

variable {K : Type*} [Field K]

/-- **Bölen değişken okunur.** -/
theorem reads_pos_of_X_dvd (F : Formula K) {x : ℕ} (hdiv : X x ∣ F.toPoly)
    (hne : F.toPoly ≠ 0) : 0 < F.reads x := by
  classical
  obtain ⟨q, hq⟩ := hdiv
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hne (by rw [hq, mul_zero])
  have hdeg : F.toPoly.degreeOf x = q.degreeOf x + 1 := by
    rw [hq, mul_comm]
    exact (degreeOf_mul_X_eq_degreeOf_add_one_iff x q).mpr hq0
  have hv : x ∈ F.toPoly.vars := (mem_vars_iff_degreeOf_ne_zero).mpr (by omega)
  have hl := vars_toPoly_subset F hv
  simp only [List.mem_toFinset, List.mem_map, Prod.exists] at hl
  obtain ⟨p, x', hp, rfl⟩ := hl
  rw [reads_eq_countP, List.countP_pos_iff]
  exact ⟨(p, x'), hp, by simp⟩

end Appear

section EndNodes

variable {K : Type*} {F : Formula K} {k : ℕ} {P : ℕ → List Bool}

/-- Omurga ucu: omurgada, geçerli ve ya kapı değil ya da hiçbir çocuğu omurgada değil. -/
def EndNode (F : Formula K) (k : ℕ) (P : ℕ → List Bool) (c : List Bool) : Prop :=
  OnSpine k P c ∧ ∃ G, F.subAt c = some G ∧
    (G.isGate = false ∨ (¬ OnSpine k P (c ++ [false]) ∧ ¬ OnSpine k P (c ++ [true])))

theorem endNode_prefix_eq {c c' : List Bool} (hc : EndNode F k P c) (hc' : EndNode F k P c')
    (hcc : c <+: c') : c = c' := by
  by_contra hne
  obtain ⟨w, hw⟩ := hcc
  have hw0 : w ≠ [] := by
    rintro rfl
    exact hne (by simpa using hw)
  obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil hw0
  obtain ⟨_, G, hG, hcase⟩ := hc
  have hUb : OnSpine k P (c ++ [b]) := onSpine_of_prefix hc'.1 ⟨w', by rw [← hw]; simp⟩
  rcases hcase with hng | ⟨h1, h2⟩
  · obtain ⟨_, G', hG', _⟩ := hc'
    rw [← hw, subAt_append, hG] at hG'
    cases G <;> simp [isGate, subAt] at hng hG'
  · cases b
    · exact h1 hUb
    · exact h2 hUb

/-- **Bir omurgada en çok bir uç vardır.** -/
theorem endNode_unique {c c' : List Bool} {t : ℕ} (hc : EndNode F k P c)
    (hc' : EndNode F k P c') (ht : c <+: P t) (ht' : c' <+: P t) : c = c' := by
  rcases List.prefix_or_prefix_of_prefix ht ht' with h | h
  · exact endNode_prefix_eq hc hc' h
  · exact (endNode_prefix_eq hc' hc h).symm

open Classical in
/-- **Uçların altındaki seçilmiş değişkenler en çok `2k`** (madde 10.1). -/
theorem card_endVars_le {I : Finset ℕ}
    (hside : ∀ c, ¬ OnSpine k P c → ∀ G, F.subAt c = some G →
      ((G.leafList.map Prod.snd).toFinset ∩ I).card ≤ 1) :
    (I.filter (fun x => ∃ c, EndNode F k P c ∧ ∃ q, (q, x) ∈ F.leafList ∧ c <+: q)).card
      ≤ k * 2 := by
  classical
  set E := I.filter (fun x => ∃ c, EndNode F k P c ∧ ∃ q, (q, x) ∈ F.leafList ∧ c <+: q)
  have hex : ∀ x ∈ E, ∃ c q t, EndNode F k P c ∧ (q, x) ∈ F.leafList ∧ c <+: q ∧ t < k ∧
      c <+: P t := by
    intro x hx
    obtain ⟨_, c, hc, q, hq, hcq⟩ := Finset.mem_filter.mp hx
    obtain ⟨t, ht, hct⟩ := hc.1
    exact ⟨c, q, t, hc, hq, hcq, ht, hct⟩
  choose! cf qf tf hspec using hex
  let g : ℕ → ℕ × Bool := fun x => (tf x, (qf x).getD (cf x).length false)
  have hmaps : ∀ x ∈ E, g x ∈ Finset.range k ×ˢ (Finset.univ : Finset Bool) := by
    intro x hx
    simp only [g, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    exact (hspec x hx).2.2.2.1
  have hinj : Set.InjOn g E := by
    intro x hx y hy hgxy
    simp only [g, Prod.mk.injEq] at hgxy
    obtain ⟨hEx, hqx, hcqx, htx, hPx⟩ := hspec x hx
    obtain ⟨hEy, hqy, hcqy, hty, hPy⟩ := hspec y hy
    have hcc : cf x = cf y := endNode_unique hEx hEy hPx (hgxy.1 ▸ hPy)
    have hxI : x ∈ I := (Finset.mem_filter.mp hx).1
    have hyI : y ∈ I := (Finset.mem_filter.mp hy).1
    obtain ⟨hU, G, hG, hcase⟩ := hEx
    obtain ⟨ex, hex'⟩ := hcqx
    obtain ⟨ey, hey'⟩ := hcqy
    rw [← hcc] at hey'
    have hGx : (ex, x) ∈ G.leafList := (mem_leafList_subAt _ F G hG ex x).mpr (hex' ▸ hqx)
    have hGy : (ey, y) ∈ G.leafList := (mem_leafList_subAt _ F G hG ey y).mpr (hey' ▸ hqy)
    have hbx : (qf x).getD (cf x).length false = ex.getD 0 false := by
      rw [← hex', List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    have hby : (qf y).getD (cf y).length false = ey.getD 0 false := by
      rw [← hcc, ← hey', List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    have hb : ex.getD 0 false = ey.getD 0 false := by rw [← hbx, ← hby, hgxy.2]
    cases G with
    | leaf i a b' =>
      simp only [leafList, List.mem_singleton, Prod.mk.injEq] at hGx hGy
      rw [hGx.2, hGy.2]
    | const d => simp [leafList] at hGx
    | add α β L R =>
      rcases hcase with hng | ⟨h1, h2⟩
      · simp [isGate] at hng
      · rcases mem_leafList_node hGx with ⟨px, rfl, hpx⟩ | ⟨px, rfl, hpx⟩ <;>
          rcases mem_leafList_node hGy with ⟨py, rfl, hpy⟩ | ⟨py, rfl, hpy⟩ <;>
          simp at hb
        · have hsub : F.subAt (cf x ++ [false]) = some L := by
            rw [subAt_child false hG]; simp [subAt, subAt_nil]
          have hc1 := hside _ h1 L hsub
          exact Finset.card_le_one.mp hc1 x
            (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(px, x), hpx, rfl⟩),
              hxI⟩) y
            (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(py, y), hpy, rfl⟩),
              hyI⟩)
        · have hsub : F.subAt (cf x ++ [true]) = some R := by
            rw [subAt_child true hG]; simp [subAt, subAt_nil]
          have hc1 := hside _ h2 R hsub
          exact Finset.card_le_one.mp hc1 x
            (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(px, x), hpx, rfl⟩),
              hxI⟩) y
            (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(py, y), hpy, rfl⟩),
              hyI⟩)
    | mul α β L R =>
      rcases hcase with hng | ⟨h1, h2⟩
      · simp [isGate] at hng
      · rcases mem_leafList_node hGx with ⟨px, rfl, hpx⟩ | ⟨px, rfl, hpx⟩ <;>
          rcases mem_leafList_node hGy with ⟨py, rfl, hpy⟩ | ⟨py, rfl, hpy⟩ <;>
          simp at hb
        · have hsub : F.subAt (cf x ++ [false]) = some L := by
            rw [subAt_child false hG]; simp [subAt, subAt_nil]
          have hc1 := hside _ h1 L hsub
          exact Finset.card_le_one.mp hc1 x
            (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(px, x), hpx, rfl⟩),
              hxI⟩) y
            (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(py, y), hpy, rfl⟩),
              hyI⟩)
        · have hsub : F.subAt (cf x ++ [true]) = some R := by
            rw [subAt_child true hG]; simp [subAt, subAt_nil]
          have hc1 := hside _ h2 R hsub
          exact Finset.card_le_one.mp hc1 x
            (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(px, x), hpx, rfl⟩),
              hxI⟩) y
            (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(py, y), hpy, rfl⟩),
              hyI⟩)
  calc E.card = (E.image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range k ×ˢ (Finset.univ : Finset Bool)).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact hmaps x hx
    _ = k * 2 := by simp

end EndNodes

section Main

/-- Yapı sınırı: `|H| + 1 ≤ Bnd k` (`|σ| = 2^k (k+1)` yuva, tam matris cebiri). -/
def Bnd (k : ℕ) : ℕ := 2 ^ (2 ^ k * (k + 1)) * 2 ^ (2 ^ k * (k + 1))

/-- Parça başına profil rengi (parça göstergesi × katman × katman). -/
abbrev ColorT (k : ℕ) := (Fin k → Bool) → Fin k → Fin k → Bool

/-- Ramsey eşiği. -/
def ramseyN (k : ℕ) : ℕ :=
  chainBound (Fintype.card (ColorT k)) (Fintype.card (ColorT k) * Bnd k + 1)

/-- **Açık N(k).** Omurga seçimi (`towerE k`, çatışma `k² + 1`), uç temizliği (`2k`), imza
sınıfları (`(k+1)^(2^k)`), Ramsey (`ramseyN k`) ve yapı sınırı (`Bnd k`) birleşimi. -/
def NK (k : ℕ) : ℕ := towerE k ((k * k + 1) * ((k + 1) ^ (2 ^ k) * ramseyN k + k * 2)) + 1

theorem two_le_Bnd (k : ℕ) : 2 ≤ Bnd k := by
  have h1 : 1 ≤ 2 ^ k * (k + 1) := Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos k)
  have h2 : 2 ^ 1 ≤ 2 ^ (2 ^ k * (k + 1)) := Nat.pow_le_pow_right (by norm_num) h1
  have h3 : 1 ≤ 2 ^ (2 ^ k * (k + 1)) := Nat.one_le_two_pow
  unfold Bnd
  calc 2 = 2 ^ 1 * 1 := by norm_num
    _ ≤ 2 ^ (2 ^ k * (k + 1)) * 2 ^ (2 ^ k * (k + 1)) := Nat.mul_le_mul h2 h3

/-- **Genel temsil zorluğu teoremi, değişken kümesi biçimi.** `F` read-k, polinomu sıfır değil,
NX hipotezini sağlıyor ve `∏_{i ∈ S} x_i`'ye bölünüyorsa `|S| < NK k`. -/
theorem representation_hardness_set {K : Type*} [Field K] (F : Formula K) (k : ℕ)
    (S : Finset ℕ) (hk : F.ReadK k) (hne : F.toPoly ≠ 0) (hH : F.NonzeroAtZero)
    (hdiv : (∏ i ∈ S, X i) ∣ F.toPoly) : S.card < NK k := by
  classical
  -- normalleştirme (α = 0 kapıları sabitlere)
  have htp : (norm F).toPoly = F.toPoly := toPoly_norm F
  have hk0 : (norm F).ReadK k := hk.norm
  have hW : (norm F).WellFormed := wellFormed_norm F
  have hH0 : (norm F).NonzeroAtZero := hH.norm
  have hne0 : (norm F).toPoly ≠ 0 := by rw [htp]; exact hne
  have hdiv0 : (∏ i ∈ S, X i) ∣ (norm F).toPoly := by rw [htp]; exact hdiv
  set F₀ := norm F
  -- her değişken okunur
  have hpos : ∀ x ∈ S, 0 < F₀.reads x := fun x hx =>
    reads_pos_of_X_dvd F₀ (dvd_trans (Finset.dvd_prod_of_mem _ hx) hdiv0) hne0
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · by_contra hcon
    have hn : 0 < S.card := by unfold NK at hcon; omega
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hn
    have h1 := hpos x0 hx0
    have h2 := hk0 x0
    omega
  -- omurga ve madde 8 seçimi
  obtain ⟨P, I, hIX, hXcard, -, hside0⟩ :=
    side_subtree_select_readK F₀ k hk0 S hpos
  have hside : ∀ c, ¬ OnSpine k P c → ∀ G, F₀.subAt c = some G →
      ((G.leafList.map Prod.snd).toFinset ∩ I).card ≤ 1 := fun c hc G hG =>
    (hside0 c hc G hG).1
  by_contra hcon
  push Not at hcon
  have hIbig : (k + 1) ^ (2 ^ k) * ramseyN k + k * 2 ≤ I.card := by
    by_contra hsmall
    push Not at hsmall
    have h1 : (k * k + 1) * I.card ≤ (k * k + 1) * ((k + 1) ^ (2 ^ k) * ramseyN k + k * 2) :=
      Nat.mul_le_mul_left _ hsmall.le
    have h2 := towerE_mono k h1
    unfold NK at hcon
    omega
  -- uç temizliği (madde 10.1)
  set Pend : ℕ → Prop := fun x => ∃ c, EndNode F₀ k P c ∧ ∃ q, (q, x) ∈ F₀.leafList ∧ c <+: q
  have hE : (I.filter Pend).card ≤ k * 2 := card_endVars_le hside
  set I₁ := I.filter (fun x => ¬ Pend x)
  have hI₁ : (k + 1) ^ (2 ^ k) * ramseyN k ≤ I₁.card := by
    have e : (I.filter Pend).card + I₁.card = I.card := by
      convert Finset.card_filter_add_card_filter_not (s := I) Pend
    omega
  -- imza güvercin yuvası (madde 10.3)
  let sig : ℕ → (Fin k → Bool) → Fin (k + 1) := fun x T =>
    ⟨min (depths F₀ k P x T).card k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hcardsig : (Finset.univ : Finset ((Fin k → Bool) → Fin (k + 1))).card =
      (k + 1) ^ (2 ^ k) := by
    simp [Fintype.card_bool, Fintype.card_fin]
  obtain ⟨s0, -, hs0⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := I₁) (t := Finset.univ) (f := sig) (n := ramseyN k) (fun _ _ => Finset.mem_univ _)
    Finset.univ_nonempty (by rw [hcardsig]; exact hI₁)
  set I₂ := I₁.filter (fun x => sig x = s0)
  -- profil rengiyle Ramsey (madde 10.4)
  let col : ℕ → ℕ → ColorT k := fun x y T a b =>
    decide (pos F₀ k P T x a < pos F₀ k P T y b)
  obtain ⟨H, hHsub, hHcard, κ0, hmono⟩ := ordered_ramsey col (Bnd k) I₂ hs0
  have hHI₁ : H ⊆ I₁ := hHsub.trans (Finset.filter_subset _ _)
  have hHI : H ⊆ I := hHI₁.trans (Finset.filter_subset _ _)
  have h3 : 3 ≤ H.card := by have := two_le_Bnd k; omega
  obtain ⟨i0, hi0, i1, hi1, i2, hi2, h01, h12⟩ := exists_three h3
  let cnt : (Fin k → Bool) → ℕ := fun T => (s0 T).val
  have hcntk : ∀ T, cnt T ≤ k := fun T => Nat.lt_succ_iff.mp (s0 T).isLt
  have hcnt : ∀ T, ∀ x ∈ H, (depths F₀ k P x T).card = cnt T := by
    intro T x hx
    have hsx : sig x = s0 := (Finset.mem_filter.mp (hHsub hx)).2
    have e := congrArg Fin.val (congrFun hsx T)
    have hle : (depths F₀ k P x T).card ≤ k := by
      rw [card_depths]
      exact le_trans (card_readNodes_le_reads x T) (hk0 x)
    simp only [sig, min_eq_left hle] at e
    exact e
  have hprof : ∀ T, ReadProfile H (cnt T) (fun x a => pos F₀ k P T x a) := by
    intro T
    refine ⟨?_, ?_, ?_⟩
    · intro i hi b hb a hab
      exact pos_strictMono hab (by rw [hcnt T i hi]; exact hb)
    · intro i hi j hj a ha b hb heq
      have hmi := pos_mem (F := F₀) (k := k) (P := P) (T := T) (x := i)
        (by rw [hcnt T i hi]; exact ha)
      have hmj := pos_mem (F := F₀) (k := k) (P := P) (T := T) (x := j)
        (by rw [hcnt T j hj]; exact hb)
      obtain ⟨d, hd, hdl⟩ := Finset.mem_image.mp hmi
      obtain ⟨d', hd', hdl'⟩ := Finset.mem_image.mp hmj
      rw [mem_readNodes] at hd hd'
      have hdd : d = d' := eq_of_part_length hd.1.1.1 (hd.2.trans hd'.2.symm)
        (hdl.trans (heq.trans hdl'.symm))
      subst hdd
      have hij : i = j := readAt_unique hside (hHI hi) (hHI hj) hd.1 hd'.1
      subst hij
      refine ⟨rfl, ?_⟩
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · have := pos_strictMono (F := F₀) (k := k) (P := P) (T := T) (x := i) h
          (by rw [hcnt T i hi]; exact hb)
        omega
      · have := pos_strictMono (F := F₀) (k := k) (P := P) (T := T) (x := i) h
          (by rw [hcnt T i hi]; exact ha)
        omega
    · intro i hi j hj i' hi' j' hj' hij hij' a ha b hb
      have e : col i j = col i' j' := (hmono i hi j hj hij).trans (hmono i' hi' j' hj' hij').symm
      have e2 := congrFun (congrFun (congrFun e T) ⟨a, lt_of_lt_of_le ha (hcntk T)⟩)
        ⟨b, lt_of_lt_of_le hb (hcntk T)⟩
      simp only [col] at e2
      exact decide_eq_decide.mp e2
  have hend : ∀ c, OnSpine k P c → ∀ G, F₀.subAt c = some G →
      (G.isGate = false ∨ (¬ OnSpine k P (c ++ [false]) ∧ ¬ OnSpine k P (c ++ [true]))) →
      ∀ q x, (q, x) ∈ G.leafList → x ∉ H := by
    intro c hc G hG hcase q x hq hxH
    have hx1 := (Finset.mem_filter.mp (hHI₁ hxH)).2
    exact hx1 ⟨c, ⟨hc, G, hG, hcase⟩, c ++ q, (mem_leafList_subAt c F₀ G hG q x).mp hq,
      List.prefix_append _ _⟩
  have hS : Setup F₀ k P H I i0 i1 cnt :=
    ⟨hkpos, hk0, hside, hHI, h3, hi0, hi1, h01, hcnt, hprof, hend⟩
  have hdivH : (∏ x ∈ H, X x) ∣ F₀.toPoly :=
    dvd_trans (Finset.prod_dvd_prod_of_subset H S X (hHI.trans hIX)) hdiv0
  have hfin := hardness_of_structure hS hW hH0 hne0 hdivH
  have : H.card + 1 ≤ Bnd k := hfin
  omega

/-- **Genel temsil zorluğu teoremi (madde 11).** `F` read-k, polinomu sıfır değil, NX hipotezini
sağlıyor ve `x_0 ⋯ x_{n-1}`'e bölünüyorsa `n < NK k`. -/
theorem representation_hardness {K : Type*} [Field K] (F : Formula K) (k n : ℕ)
    (hk : F.ReadK k) (hne : F.toPoly ≠ 0) (hH : F.NonzeroAtZero)
    (hdiv : (∏ i ∈ Finset.range n, X i) ∣ F.toPoly) : n < NK k := by
  simpa using representation_hardness_set F k (Finset.range n) hk hne hH hdiv

/-- **Read-5 sonucu.** -/
theorem representation_hardness_read5 {K : Type*} [Field K] (F : Formula K) (n : ℕ)
    (hk : F.ReadK 5) (hne : F.toPoly ≠ 0) (hH : F.NonzeroAtZero)
    (hdiv : (∏ i ∈ Finset.range n, X i) ∣ F.toPoly) : n < NK 5 :=
  representation_hardness F 5 n hk hne hH hdiv

end Main

end Formula

end NexusPit
