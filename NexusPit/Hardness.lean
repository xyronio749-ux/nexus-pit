import NexusPit.SlotRep
import NexusPit.Bridge
import Mathlib.Algebra.MvPolynomial.Rename

/-!
NEXUS-PIT — NX-092 madde 10.12 (soyut biçim): yuva/etiket yapısından rank engeline.

`abstract_hardness`: formülde omurga birleşimi `U`, yuva ataması `slot`, etiket `lab` ve yuva
yönü `bwd` yerel koşulları (`Good`, `LabGood`, `SideVars`, `GateUnits`) sağlasın; bütün
etiketler artan `xs` listesinde olsun. Polinom sıfır değilse ve `∏_{x ∈ xs} x`'e bölünüyorsa
`|xs| + 1 ≤ 2^|σ| · 2^|σ|`.

İspat: temsil teoremi (`rep`) + açık katsayılar + geri yuvaların transpozu + Kronecker karışık
çarpımı (`piKron_list_prod`) ⇒ `p = Σ_q c_q · (∏_{x ∈ xs} 𝒩_x) (g₁ q) (g₂ q)`; değişkenler
`0, …, m-1` olarak yeniden adlandırılır ve `rank_obstruction_matPoly` uygulanır.
Matris temsili bir varsayım DEĞİLDİR: formülden kurulur; varsayımlar yalnız yerel yapı
koşullarıdır.
-/

namespace NexusPit

open MvPolynomial Matrix

section PiKronUnit

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
theorem piKron_map (T : σ → Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)) :
    (piKron T).map constantCoeff = piKron (fun τ => (T τ).map constantCoeff) := by
  ext i i'
  simp [piKron_apply, Matrix.map_apply, map_prod]

theorem isUnit_piKron (T : σ → Matrix (Fin 2) (Fin 2) K) (hT : ∀ τ, IsUnit (T τ)) :
    IsUnit (piKron T) := by
  have h1 : piKron T * piKron (fun τ => (T τ)⁻¹) = 1 := by
    rw [← piKron_mul]
    have : (fun τ => T τ * (T τ)⁻¹) = fun _ => (1 : Matrix (Fin 2) (Fin 2) K) := by
      funext τ
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hT τ))
    rw [this, piKron_one]
  exact ⟨⟨_, _, h1, mul_eq_one_comm.mp h1⟩, rfl⟩

end PiKronUnit

namespace Formula

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]
variable (U : List Bool → Prop) [DecidablePred U] (slot : List Bool → Option σ)
  (lab : List Bool → ℕ)

/-- **Soyut temsil zorluğu.** -/
theorem abstract_hardness (F : Formula K) (xs : List ℕ) (hxs : xs.Pairwise (· < ·))
    (bwd : σ → Bool) (hG : Good U slot F [])
    (hL : LabGood U slot lab (fun τ a b => if bwd τ then b < a else a < b) F [])
    (hlabs : ∀ τ, labs U slot lab F [] τ ⊆ xs.toFinset)
    (hSV : SideVars U slot lab F []) (hGU : GateUnits F)
    (hdiv : (∏ x ∈ xs.toFinset, X x) ∣ F.toPoly) (hne : F.toPoly ≠ 0) :
    xs.length + 1 ≤ 2 ^ Fintype.card σ * 2 ^ Fintype.card σ := by
  classical
  set B := slotProd U slot F [] with hBdef
  set S := used U slot F [] with hSdef
  obtain ⟨c, hc⟩ := exists_coeff_of_mem_Rep (rep U slot F [] hG).1
  -- sıralama verisi
  let r : σ → ℕ → ℕ → Prop := fun τ a b => if bwd τ then b < a else a < b
  let ys : σ → List ℕ := fun τ => if bwd τ then xs.reverse else xs
  have hnodup : xs.Nodup := hxs.imp (fun h => Nat.ne_of_lt h)
  have hirr : ∀ τ a, ¬ r τ a a := fun τ a => by simp only [r]; split_ifs <;> omega
  have hasym : ∀ τ a b, r τ a b → ¬ r τ b a := fun τ a b => by
    simp only [r]; split_ifs <;> omega
  have hnd : ∀ τ, (ys τ).Nodup := fun τ => by
    simp only [ys]; split_ifs
    · exact List.nodup_reverse.mpr hnodup
    · exact hnodup
  have hsort : ∀ τ, (ys τ).Pairwise (r τ) := fun τ => by
    simp only [ys, r]
    split_ifs with hb
    · rw [List.pairwise_reverse]
      exact hxs.imp (fun h => h)
    · exact hxs
  have hlabs' : ∀ τ, labs U slot lab F [] τ ⊆ (ys τ).toFinset := fun τ => by
    simp only [ys]; split_ifs
    · rw [List.toFinset_reverse]; exact hlabs τ
    · exact hlabs τ
  have hB : ∀ τ, B τ = ((ys τ).map (labProd U slot lab F [] τ)).prod :=
    slotProd_eq_prod U slot lab r hirr hasym ys hnd hsort F [] hG hL hlabs'
  -- transpoz hizalama
  let Q' : σ → ℕ → Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K) := fun τ x =>
    if bwd τ then (labProd U slot lab F [] τ x)ᵀ else labProd U slot lab F [] τ x
  have hB' : ∀ τ, (if bwd τ then (B τ)ᵀ else B τ) = (xs.map (Q' τ)).prod := by
    intro τ
    rw [hB τ]
    simp only [ys, Q']
    split_ifs
    · rw [Matrix.transpose_list_prod, List.map_map, List.map_reverse, List.reverse_reverse]
      rfl
    · rfl
  let 𝒩 : ℕ → Matrix (σ → Fin 2) (σ → Fin 2) (MvPolynomial ℕ K) :=
    fun x => piKron (fun τ => Q' τ x)
  have hpk : piKron (fun τ => if bwd τ then (B τ)ᵀ else B τ) = (xs.map 𝒩).prod := by
    rw [show (fun τ => if bwd τ then (B τ)ᵀ else B τ) = fun τ => (xs.map (Q' τ)).prod from
      funext hB']
    exact piKron_list_prod Q' xs
  let g₁ : (σ → Fin 2) × (σ → Fin 2) → σ → Fin 2 := fun q =>
    mixIdx bwd (fixOut S q.1) (fixOut S q.2)
  let g₂ : (σ → Fin 2) × (σ → Fin 2) → σ → Fin 2 := fun q =>
    mixIdx bwd (fixOut S q.2) (fixOut S q.1)
  have hp1 : F.toPoly = ∑ q, C (c q) * (xs.map 𝒩).prod (g₁ q) (g₂ q) := by
    rw [hc]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [piKron_transpose_mix bwd B, hpk]
  -- yeniden adlandırma: xs[l] ↦ l
  set m := xs.length with hm
  let idx : ℕ → ℕ := fun y => if y ∈ xs then List.idxOf y xs else m + y
  have hidx_lt : ∀ y ∈ xs, List.idxOf y xs < m := fun y hy => List.idxOf_lt_length_of_mem hy
  have hinj : Function.Injective idx := by
    intro a b hab
    simp only [idx] at hab
    by_cases ha : a ∈ xs <;> by_cases hb : b ∈ xs <;> simp only [ha, hb, ↓reduceIte] at hab
    · exact List.idxOf_inj ha |>.mp hab
    · have := hidx_lt a ha; omega
    · have := hidx_lt b hb; omega
    · omega
  have hidx_get : ∀ l (hl : l < m), idx (xs[l]'hl) = l := by
    intro l hl
    simp only [idx, List.getElem_mem, ↓reduceIte]
    exact hnodup.idxOf_getElem l hl
  let 𝒩' : ℕ → Matrix (σ → Fin 2) (σ → Fin 2) (MvPolynomial ℕ K) :=
    fun l => (𝒩 (xs.getD l 0)).map (rename idx)
  have hxsmap : ∀ f : ℕ → Matrix (σ → Fin 2) (σ → Fin 2) (MvPolynomial ℕ K),
      xs.map f = (List.range m).map (fun l => f (xs.getD l 0)) := by
    intro f
    apply List.ext_getElem
    · simp [hm]
    · intro i h1 h2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]
  have hp2 : rename idx F.toPoly =
      ∑ q, C (c q) * ((List.range m).map 𝒩').prod (g₁ q) (g₂ q) := by
    rw [hp1, map_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [map_mul, rename_C]
    congr 1
    have e : ((xs.map 𝒩).prod).map (rename idx) = ((List.range m).map 𝒩').prod := by
      rw [show ((xs.map 𝒩).prod).map (rename idx) =
          (RingHom.mapMatrix (rename idx : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K).toRingHom)
            (xs.map 𝒩).prod from rfl, map_list_prod, List.map_map, hxsmap]
      rfl
    rw [← e]
    rfl
  -- değişkenler
  have hQin : ∀ τ x, MatIn ({x} : Set ℕ) (Q' τ x) := by
    intro τ x i j
    simp only [Q']
    split_ifs
    · exact labProd_in U slot lab F [] hSV τ x j i
    · exact labProd_in U slot lab F [] hSV τ x i j
  have hvars : ∀ l < m, ∀ i j, (𝒩' l i j).vars ⊆ {l} := by
    intro l hl i j
    have hmem : 𝒩 (xs.getD l 0) i j ∈ supported K ({xs.getD l 0} : Set ℕ) := by
      simp only [𝒩, piKron_apply]
      exact Subalgebra.prod_mem _ (fun τ _ => hQin τ _ _ _)
    rw [mem_supported] at hmem
    intro v hv
    have hv' := vars_rename idx _ hv
    rw [Finset.mem_image] at hv'
    obtain ⟨w, hw, rfl⟩ := hv'
    have := hmem (Finset.mem_coe.mpr hw)
    rw [Set.mem_singleton_iff] at this
    rw [this, Finset.mem_singleton]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    exact hidx_get l hl
  -- 0'da tersinirlik
  have hunit : ∀ l < m, IsUnit ((𝒩' l).map constantCoeff) := by
    intro l _
    have e : (𝒩' l).map constantCoeff = (𝒩 (xs.getD l 0)).map constantCoeff := by
      ext i j
      simp [𝒩', constantCoeff_rename]
    rw [e, piKron_map]
    apply isUnit_piKron
    intro τ
    simp only [Q']
    split_ifs
    · rw [Matrix.transpose_map]
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
      exact labProd_unit U slot lab F [] hGU τ _
    · exact labProd_unit U slot lab F [] hGU τ _
  -- bölünme ve sıfır olmama
  have hdiv' : (∏ i ∈ Finset.range m, X i) ∣ rename idx F.toPoly := by
    have h := map_dvd (rename idx : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K) hdiv
    rw [map_prod] at h
    simp only [rename_X] at h
    have himg : xs.toFinset.image idx = Finset.range m := by
      ext l
      simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_range]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simp only [idx, hy, ↓reduceIte]
        exact hidx_lt y hy
      · intro hl
        exact ⟨xs[l]'hl, List.getElem_mem hl, hidx_get l hl⟩
    rw [← himg, Finset.prod_image (fun a _ b _ h => hinj h)]
    exact h
  have hne' : rename idx F.toPoly ≠ 0 := by
    intro h0
    apply hne
    apply rename_injective idx hinj
    rw [h0, map_zero]
  have hfin := rank_obstruction_matPoly m 𝒩' hvars hunit c g₁ g₂ _ hp2 hdiv' hne'
  simpa [Fintype.card_fun] using hfin

end Formula

end NexusPit
