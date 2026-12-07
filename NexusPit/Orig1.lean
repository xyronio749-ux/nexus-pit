import NexusPit.Item13

/-!
NEXUS-PIT — NX-094 (1): özgün ağaçta değerlendirme için yapı taşları.

* `relabel`: değişken etiketlerini yeniden adlandırma; polinom `rename` ile değişir
  (`toPoly_relabel`), etiketlerde birebirse sıfır olma ve read-k korunur.
* `pts k m b`: uzunluğu `m`, değerleri `≤ k`, sıfırdan farklı girdi sayısı `≤ b` olan bütün
  listeler; tam ızgara kurulmaz (`mem_pts`, `length_pts_le ≤ ((m+1)(k+1))^b`).
* `addP`, `lineP`: açık listelerle `h + σ` ve `σ + t·h`.
* `proc_subs_corr`, `procIn_properSubs_corr`: temizlenmiş formülün her alt formülünün
  değeri, ÖZGÜN formülün sıfır olmayan, sabit olmayan bir alt formülünün değeridir. Böylece
  temizlenmiş formül yalnız ispatta kullanılır; algoritma özgün ağacı değerlendirir.
-/

namespace NexusPit

namespace Formula

open MvPolynomial

section Relabel

variable {K : Type*}

/-- Değişken etiketlerini `ρ` ile yeniden adlandırma. -/
def relabel (ρ : ℕ → ℕ) : Formula K → Formula K
  | leaf i a b => leaf (ρ i) a b
  | const c => const c
  | add α β L R => add α β (L.relabel ρ) (R.relabel ρ)
  | mul α β L R => mul α β (L.relabel ρ) (R.relabel ρ)

theorem leafList_relabel (ρ : ℕ → ℕ) : ∀ F : Formula K,
    (F.relabel ρ).leafList = F.leafList.map (fun u => (u.1, ρ u.2))
  | leaf i a b => rfl
  | const c => rfl
  | add α β L R => by
      simp [relabel, leafList, leafList_relabel ρ L, leafList_relabel ρ R, List.map_map,
        Function.comp_def]
  | mul α β L R => by
      simp [relabel, leafList, leafList_relabel ρ L, leafList_relabel ρ R, List.map_map,
        Function.comp_def]

theorem mem_leafVars_relabel {ρ : ℕ → ℕ} {F : Formula K} {j : ℕ} :
    j ∈ (F.relabel ρ).leafVars ↔ ∃ j' ∈ F.leafVars, ρ j' = j := by
  simp only [mem_leafVars', leafList_relabel, List.map_map, List.mem_map, Function.comp_def]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.2, ⟨u, hu, rfl⟩, rfl⟩
  · rintro ⟨j', ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, rfl⟩

theorem fsize_relabel (ρ : ℕ → ℕ) : ∀ F : Formula K, fsize (F.relabel ρ) = fsize F
  | leaf _ _ _ => rfl
  | const _ => rfl
  | add _ _ L R => by simp [relabel, fsize, fsize_relabel ρ L, fsize_relabel ρ R]
  | mul _ _ L R => by simp [relabel, fsize, fsize_relabel ρ L, fsize_relabel ρ R]

theorem relabel_congr (ρ ρ' : ℕ → ℕ) : ∀ F : Formula K,
    (∀ j ∈ F.leafVars, ρ j = ρ' j) → F.relabel ρ = F.relabel ρ'
  | leaf i a b, h => by
      have : i ∈ (leaf i a b : Formula K).leafVars := by simp [mem_leafVars', leafList]
      simp [relabel, h i this]
  | const c, _ => rfl
  | add α β L R, h => by
      simp only [relabel]
      rw [relabel_congr ρ ρ' L (fun j hj => h j (mem_leafVars_add.mpr (Or.inl hj))),
        relabel_congr ρ ρ' R (fun j hj => h j (mem_leafVars_add.mpr (Or.inr hj)))]
  | mul α β L R, h => by
      simp only [relabel]
      rw [relabel_congr ρ ρ' L (fun j hj => h j (mem_leafVars_mul.mpr (Or.inl hj))),
        relabel_congr ρ ρ' R (fun j hj => h j (mem_leafVars_mul.mpr (Or.inr hj)))]

theorem relabel_relabel (ρ ρ' : ℕ → ℕ) : ∀ F : Formula K,
    (F.relabel ρ).relabel ρ' = F.relabel (fun j => ρ' (ρ j))
  | leaf _ _ _ => rfl
  | const _ => rfl
  | add _ _ L R => by simp [relabel, relabel_relabel ρ ρ' L, relabel_relabel ρ ρ' R]
  | mul _ _ L R => by simp [relabel, relabel_relabel ρ ρ' L, relabel_relabel ρ ρ' R]

theorem relabel_id : ∀ F : Formula K, F.relabel (fun j => j) = F
  | leaf _ _ _ => rfl
  | const _ => rfl
  | add _ _ L R => by simp [relabel, relabel_id L, relabel_id R]
  | mul _ _ L R => by simp [relabel, relabel_id L, relabel_id R]

theorem toPoly_relabel [Field K] (ρ : ℕ → ℕ) : ∀ F : Formula K,
    (F.relabel ρ).toPoly = rename ρ F.toPoly
  | leaf i a b => by simp [relabel, toPoly]
  | const c => by simp [relabel, toPoly]
  | add α β L R => by simp [relabel, toPoly, toPoly_relabel ρ L, toPoly_relabel ρ R]
  | mul α β L R => by simp [relabel, toPoly, toPoly_relabel ρ L, toPoly_relabel ρ R]

/-- **Yeniden adlandırma sıfır olmayı korur** (etiketlerde sol tersi olan `ρ`). -/
theorem toPoly_relabel_eq_zero_iff [Field K] (ρ ρ' : ℕ → ℕ) (F : Formula K)
    (h : ∀ j ∈ F.leafVars, ρ' (ρ j) = j) : (F.relabel ρ).toPoly = 0 ↔ F.toPoly = 0 := by
  constructor
  · intro h0
    have e : (F.relabel ρ).relabel ρ' = F := by
      rw [relabel_relabel, relabel_congr _ (fun j => j) F h, relabel_id]
    rw [← e, toPoly_relabel, h0, map_zero]
  · intro h0
    rw [toPoly_relabel, h0, map_zero]

theorem reads_relabel (ρ : ℕ → ℕ) (F : Formula K) (i : ℕ) :
    (F.relabel ρ).reads i = F.leafList.countP (fun u => decide (ρ u.2 = i)) := by
  rw [reads_eq_countP, leafList_relabel, List.countP_map]
  rfl

/-- **Read-k korunur** (etiketlerde birebir `ρ`). -/
theorem readK_relabel (ρ : ℕ → ℕ) (F : Formula K) (k : ℕ) (hk : F.ReadK k)
    (hinj : ∀ j₁ ∈ F.leafVars, ∀ j₂ ∈ F.leafVars, ρ j₁ = ρ j₂ → j₁ = j₂) :
    (F.relabel ρ).ReadK k := by
  intro i
  rw [reads_relabel]
  by_cases h : ∃ j ∈ F.leafVars, ρ j = i
  · obtain ⟨j, hj, rfl⟩ := h
    have e : F.leafList.countP (fun u => decide (ρ u.2 = ρ j)) =
        F.leafList.countP (fun u => decide (u.2 = j)) := by
      apply List.countP_congr
      intro u hu
      simp only [decide_eq_true_eq]
      constructor
      · intro e
        exact hinj _ (mem_leafVars'.mpr (List.mem_map_of_mem hu)) _ hj e
      · intro e
        rw [e]
    rw [e, ← reads_eq_countP]
    exact hk j
  · rw [List.countP_eq_zero.mpr]
    · exact Nat.zero_le _
    · intro u hu h'
      apply h
      exact ⟨u.2, mem_leafVars'.mpr (List.mem_map_of_mem hu), by simpa using h'⟩

end Relabel

section Points

/-- Liste → nokta (eksik koordinatlar 0). -/
def pt (xs : List ℕ) (j : ℕ) : ℕ := xs.getD j 0

/-- **Sınırlı destekli vuruş noktaları.** Uzunluk `m`, değerler `{0..k}`, sıfırdan farklı girdi
sayısı `≤ b`. Tam ızgara kurulmaz. -/
def pts (k : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | m + 1, b => (pts k m b).map (0 :: ·) ++
      (match b with
       | 0 => []
       | b' + 1 => (List.range k).flatMap (fun a => (pts k m b').map ((a + 1) :: ·)))

theorem length_of_mem_pts (k : ℕ) : ∀ (m b : ℕ) (xs : List ℕ), xs ∈ pts k m b → xs.length = m
  | 0, b, xs, h => by simp [pts] at h; simp [h]
  | m + 1, b, xs, h => by
      simp only [pts, List.mem_append, List.mem_map] at h
      rcases h with ⟨ys, hys, rfl⟩ | h
      · simp [length_of_mem_pts k m b ys hys]
      · cases b with
        | zero => simp at h
        | succ b' =>
            simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h
            obtain ⟨a, _, ys, hys, rfl⟩ := h
            simp [length_of_mem_pts k m b' ys hys]

theorem le_of_mem_pts (k : ℕ) : ∀ (m b : ℕ) (xs : List ℕ), xs ∈ pts k m b → ∀ a ∈ xs, a ≤ k
  | 0, b, xs, h, a, ha => by simp [pts] at h; simp [h] at ha
  | m + 1, b, xs, h, a, ha => by
      simp only [pts, List.mem_append, List.mem_map] at h
      rcases h with ⟨ys, hys, rfl⟩ | h
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact Nat.zero_le _
        · exact le_of_mem_pts k m b ys hys a ha'
      · cases b with
        | zero => simp at h
        | succ b' =>
            simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h
            obtain ⟨c, hc, ys, hys, rfl⟩ := h
            rcases List.mem_cons.mp ha with rfl | ha'
            · omega
            · exact le_of_mem_pts k m b' ys hys a ha'

/-- **Tamlık.** -/
theorem mem_pts (k : ℕ) : ∀ (m b : ℕ) (xs : List ℕ), xs.length = m → (∀ a ∈ xs, a ≤ k) →
    xs.countP (fun a => decide (a ≠ 0)) ≤ b → xs ∈ pts k m b
  | 0, b, xs, h, _, _ => by
      rw [List.length_eq_zero_iff] at h
      simp [pts, h]
  | m + 1, b, xs, h, hk, hc => by
      obtain ⟨a, ys, rfl⟩ := List.exists_cons_of_length_eq_add_one h
      have hys : ys.length = m := by simpa using h
      have hk' : ∀ c ∈ ys, c ≤ k := fun c hc => hk c (List.mem_cons_of_mem _ hc)
      simp only [pts, List.mem_append, List.mem_map]
      by_cases ha : a = 0
      · subst ha
        left
        refine ⟨ys, mem_pts k m b ys hys hk' ?_, rfl⟩
        simpa using hc
      · right
        have hc' : ys.countP (fun a => decide (a ≠ 0)) + 1 ≤ b := by
          simpa [List.countP_cons, ha] using hc
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        refine ⟨a - 1, by have := hk a List.mem_cons_self; omega, ys,
          mem_pts k m b' ys hys hk' (by omega), ?_⟩
        congr 1
        omega

theorem length_pts_le (k : ℕ) : ∀ (m b : ℕ), (pts k m b).length ≤ ((m + 1) * (k + 1)) ^ b
  | 0, b => by
      simp only [pts, List.length_singleton]
      exact Nat.one_le_pow _ _ (by positivity)
  | m + 1, 0 => by
      have := length_pts_le k m 0
      simp only [pts, List.length_append, List.length_map, List.length_nil, pow_zero] at this ⊢
      omega
  | m + 1, b' + 1 => by
      have h1 := length_pts_le k m (b' + 1)
      have h2 := length_pts_le k m b'
      simp only [pts, List.length_append, List.length_map, List.length_flatMap, List.map_const',
        List.length_range, List.sum_replicate, smul_eq_mul]
      set X := (m + 1) * (k + 1) with hX
      set Y := (m + 1 + 1) * (k + 1) with hY
      have hXY : X ≤ Y := Nat.mul_le_mul_right _ (by omega)
      have hXk : X + k ≤ Y := by rw [hX, hY]; nlinarith
      calc (pts k m (b' + 1)).length + k * (pts k m b').length ≤ X ^ (b' + 1) + k * X ^ b' :=
            Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)
        _ = X ^ b' * (X + k) := by ring
        _ ≤ Y ^ b' * Y := Nat.mul_le_mul (Nat.pow_le_pow_left hXY _) hXk
        _ = Y ^ (b' + 1) := by ring

/-- `h + σ` koordinat koordinat. -/
def addP (h σ : List ℕ) : List ℕ := List.zipWith (· + ·) h σ

/-- `σ + t·h` koordinat koordinat. -/
def lineP (σ h : List ℕ) (t : ℕ) : List ℕ := List.zipWith (fun a c => a + t * c) σ h

theorem pt_zipWith (f : ℕ → ℕ → ℕ) (hf : f 0 0 = 0) : ∀ (l₁ l₂ : List ℕ),
    l₁.length = l₂.length → ∀ j, pt (List.zipWith f l₁ l₂) j = f (pt l₁ j) (pt l₂ j)
  | [], [], _, j => by simp [pt, hf]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l₁, c :: l₂, h, 0 => by simp [pt]
  | a :: l₁, c :: l₂, h, j + 1 => by
      have := pt_zipWith f hf l₁ l₂ (by simpa using h) j
      simpa [pt] using this

theorem pt_addP (h σ : List ℕ) (hl : h.length = σ.length) (j : ℕ) :
    pt (addP h σ) j = pt h j + pt σ j :=
  pt_zipWith (· + ·) rfl h σ hl j

theorem pt_lineP (σ h : List ℕ) (t : ℕ) (hl : σ.length = h.length) (j : ℕ) :
    pt (lineP σ h t) j = pt σ j + t * pt h j :=
  pt_zipWith (fun a c => a + t * c) (by simp) σ h hl j

theorem length_addP (h σ : List ℕ) (hl : h.length = σ.length) : (addP h σ).length = σ.length := by
  simp [addP, hl]

theorem length_lineP (σ h : List ℕ) (t : ℕ) (hl : σ.length = h.length) :
    (lineP σ h t).length = σ.length := by
  simp [lineP, hl]

theorem pt_of_length_le {xs : List ℕ} {j : ℕ} (h : xs.length ≤ j) : pt xs j = 0 := by
  simp [pt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem pt_map_range (f : ℕ → ℕ) (n j : ℕ) (hj : j < n) : pt ((List.range n).map f) j = f j := by
  simp [pt, List.getD_eq_getElem?_getD, hj]

end Points

section ProcCorr

variable {K : Type*} [Field K] [DecidableEq K]

/-- Sabit olmayan düğüm (yaprak ya da kapı). -/
def NonConst (u : Formula K) : Prop := ∀ c, u ≠ const c

omit [Field K] [DecidableEq K] in
theorem nonConst_leaf (i : ℕ) (a b : K) : NonConst (leaf i a b) := fun _ h => by cases h

omit [Field K] [DecidableEq K] in
theorem nonConst_add (α β : K) (L R : Formula K) : NonConst (add α β L R) :=
  fun _ h => by cases h

omit [Field K] [DecidableEq K] in
theorem nonConst_mul (α β : K) (L R : Formula K) : NonConst (mul α β L R) :=
  fun _ h => by cases h

omit [DecidableEq K] in
theorem combineAdd_cases (α β : K) (L R : Formula K) :
    (∃ c d, L = const c ∧ R = const d ∧ combineAdd α β L R = const (α * (c + d) + β)) ∨
    (∃ c, L = const c ∧ NonConst R ∧ combineAdd α β L R = affineApply α (α * c + β) R) ∨
    (∃ d, NonConst L ∧ R = const d ∧ combineAdd α β L R = affineApply α (α * d + β) L) ∨
    (NonConst L ∧ NonConst R ∧ combineAdd α β L R = add α β L R) := by
  cases L <;> cases R <;>
    simp [combineAdd, nonConst_leaf, nonConst_add, nonConst_mul]

omit [DecidableEq K] in
theorem combineMul_cases (α β : K) (L R : Formula K) :
    (∃ c d, L = const c ∧ R = const d ∧ combineMul α β L R = const (α * (c * d) + β)) ∨
    (∃ c, L = const c ∧ NonConst R ∧ combineMul α β L R = affineApply (α * c) β R) ∨
    (∃ d, NonConst L ∧ R = const d ∧ combineMul α β L R = affineApply (α * d) β L) ∨
    (NonConst L ∧ NonConst R ∧ combineMul α β L R = mul α β L R) := by
  cases L <;> cases R <;>
    simp [combineMul, nonConst_leaf, nonConst_add, nonConst_mul]

omit [DecidableEq K] in
theorem subs_affineApply (a b : K) (G : Formula K) :
    (affineApply a b G).subs = affineApply a b G :: G.properSubs := by
  cases G <;> rfl

omit [Field K] [DecidableEq K] in
theorem mem_subs_of_mem_properSubs {G H : Formula K} (h : H ∈ G.properSubs) : H ∈ G.subs := by
  cases G <;> simp_all [properSubs, subs]

omit [DecidableEq K] in
theorem evalF_affineApply (x : ℕ → K) (a b : K) (G : Formula K) :
    evalF x (affineApply a b G) = a * evalF x G + b := by
  rw [evalF_eq, evalF_eq, toPoly_affineApply]
  simp

theorem evalF_proc (x : ℕ → K) (G : Formula K) : evalF x (proc G) = evalF x G := by
  rw [evalF_eq, evalF_eq, toPoly_proc]

theorem evalF_of_proc_const {G : Formula K} {c : K} (h : proc G = const c) (x : ℕ → K) :
    evalF x G = c := by
  rw [← evalF_proc, h]
  rfl

theorem proc_nonConst_ne_zero {G : Formula K} (h : NonConst (proc G)) : G.toPoly ≠ 0 := by
  intro h0
  apply h 0
  cases G with
  | const c =>
      simp only [toPoly, C_eq_zero] at h0
      simp [proc, h0]
  | leaf i a b => simp [proc, h0]
  | add α β L R => simp [proc, h0]
  | mul α β L R => simp [proc, h0]

/-- **Değer eşlemesi (temizlenmiş → özgün).** -/
theorem proc_subs_corr : ∀ (G : Formula K), NonConst (proc G) → ∀ H ∈ (proc G).subs,
    ∃ u ∈ G.subs, u.toPoly ≠ 0 ∧ NonConst u ∧ ∀ x, evalF x H = evalF x u
  | const c, hG, _, _ => absurd rfl (hG c)
  | leaf i a b, hG, H, hH => by
      have hz := proc_nonConst_ne_zero hG
      have hp : proc (leaf i a b) = leaf i a b := by simp [proc, hz]
      rw [hp] at hH
      simp only [subs, List.mem_singleton] at hH
      subst hH
      exact ⟨leaf i a b, mem_subs_self _, hz, nonConst_leaf i a b, fun _ => rfl⟩
  | add α β L R, hG, H, hH => by
      have hz := proc_nonConst_ne_zero hG
      have hp : proc (add α β L R) = combineAdd α β (proc L) (proc R) := by simp [proc, hz]
      rw [hp] at hG hH
      rcases combineAdd_cases α β (proc L) (proc R) with
        ⟨c, d, _, _, h3⟩ | ⟨c, h1, h2, h3⟩ | ⟨d, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact absurd h3 (hG _)
      · rw [h3, subs_affineApply] at hH
        rcases List.mem_cons.mp hH with rfl | hH'
        · refine ⟨add α β L R, mem_subs_self _, hz, nonConst_add α β L R, fun x => ?_⟩
          rw [evalF_affineApply]
          simp only [evalF, evalF_of_proc_const h1 x, ← evalF_proc x R]
          ring
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ :=
            proc_subs_corr R h2 H (mem_subs_of_mem_properSubs hH')
          exact ⟨u, by simp [subs, hu], hu1, hu2, hu3⟩
      · rw [h3, subs_affineApply] at hH
        rcases List.mem_cons.mp hH with rfl | hH'
        · refine ⟨add α β L R, mem_subs_self _, hz, nonConst_add α β L R, fun x => ?_⟩
          rw [evalF_affineApply]
          simp only [evalF, evalF_of_proc_const h2 x, ← evalF_proc x L]
          ring
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ :=
            proc_subs_corr L h1 H (mem_subs_of_mem_properSubs hH')
          exact ⟨u, by simp [subs, hu], hu1, hu2, hu3⟩
      · rw [h3] at hH
        simp only [subs, List.mem_cons, List.mem_append] at hH
        rcases hH with rfl | hH | hH
        · refine ⟨add α β L R, mem_subs_self _, hz, nonConst_add α β L R, fun x => ?_⟩
          simp only [evalF, evalF_proc]
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ := proc_subs_corr L h1 H hH
          exact ⟨u, by simp [subs, hu], hu1, hu2, hu3⟩
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ := proc_subs_corr R h2 H hH
          exact ⟨u, by simp [subs, hu], hu1, hu2, hu3⟩
  | mul α β L R, hG, H, hH => by
      have hz := proc_nonConst_ne_zero hG
      have hp : proc (mul α β L R) = combineMul α β (proc L) (proc R) := by simp [proc, hz]
      rw [hp] at hG hH
      rcases combineMul_cases α β (proc L) (proc R) with
        ⟨c, d, _, _, h3⟩ | ⟨c, h1, h2, h3⟩ | ⟨d, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact absurd h3 (hG _)
      · rw [h3, subs_affineApply] at hH
        rcases List.mem_cons.mp hH with rfl | hH'
        · refine ⟨mul α β L R, mem_subs_self _, hz, nonConst_mul α β L R, fun x => ?_⟩
          rw [evalF_affineApply]
          simp only [evalF, evalF_of_proc_const h1 x, ← evalF_proc x R]
          ring
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ :=
            proc_subs_corr R h2 H (mem_subs_of_mem_properSubs hH')
          exact ⟨u, by simp [subs, hu], hu1, hu2, hu3⟩
      · rw [h3, subs_affineApply] at hH
        rcases List.mem_cons.mp hH with rfl | hH'
        · refine ⟨mul α β L R, mem_subs_self _, hz, nonConst_mul α β L R, fun x => ?_⟩
          rw [evalF_affineApply]
          simp only [evalF, evalF_of_proc_const h2 x, ← evalF_proc x L]
          ring
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ :=
            proc_subs_corr L h1 H (mem_subs_of_mem_properSubs hH')
          exact ⟨u, by simp [subs, hu], hu1, hu2, hu3⟩
      · rw [h3] at hH
        simp only [subs, List.mem_cons, List.mem_append] at hH
        rcases hH with rfl | hH | hH
        · refine ⟨mul α β L R, mem_subs_self _, hz, nonConst_mul α β L R, fun x => ?_⟩
          simp only [evalF, evalF_proc]
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ := proc_subs_corr L h1 H hH
          exact ⟨u, by simp [subs, hu], hu1, hu2, hu3⟩
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ := proc_subs_corr R h2 H hH
          exact ⟨u, by simp [subs, hu], hu1, hu2, hu3⟩

/-- **Kapıdaki katlanmış düğümün özalt formülleri özgün özalt formüllere karşılık gelir.** -/
theorem procIn_properSubs_corr : ∀ (v : Formula K), ∀ H ∈ (procIn v).properSubs,
    ∃ u ∈ v.properSubs, u.toPoly ≠ 0 ∧ NonConst u ∧ ∀ x, evalF x H = evalF x u
  | const c, H, hH => by simp [procIn, properSubs] at hH
  | leaf i a b, H, hH => by simp [procIn, properSubs] at hH
  | add α β L R, H, hH => by
      simp only [procIn] at hH
      rcases combineAdd_cases α β (proc L) (proc R) with
        ⟨c, d, _, _, h3⟩ | ⟨c, _, h2, h3⟩ | ⟨d, h1, _, h3⟩ | ⟨h1, h2, h3⟩
      · rw [h3] at hH
        simp [properSubs] at hH
      · rw [h3, properSubs_affineApply] at hH
        obtain ⟨u, hu, hu1, hu2, hu3⟩ := proc_subs_corr R h2 H (mem_subs_of_mem_properSubs hH)
        exact ⟨u, by simp [properSubs, hu], hu1, hu2, hu3⟩
      · rw [h3, properSubs_affineApply] at hH
        obtain ⟨u, hu, hu1, hu2, hu3⟩ := proc_subs_corr L h1 H (mem_subs_of_mem_properSubs hH)
        exact ⟨u, by simp [properSubs, hu], hu1, hu2, hu3⟩
      · rw [h3] at hH
        simp only [properSubs, List.mem_append] at hH
        rcases hH with hH | hH
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ := proc_subs_corr L h1 H hH
          exact ⟨u, by simp [properSubs, hu], hu1, hu2, hu3⟩
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ := proc_subs_corr R h2 H hH
          exact ⟨u, by simp [properSubs, hu], hu1, hu2, hu3⟩
  | mul α β L R, H, hH => by
      simp only [procIn] at hH
      rcases combineMul_cases α β (proc L) (proc R) with
        ⟨c, d, _, _, h3⟩ | ⟨c, _, h2, h3⟩ | ⟨d, h1, _, h3⟩ | ⟨h1, h2, h3⟩
      · rw [h3] at hH
        simp [properSubs] at hH
      · rw [h3, properSubs_affineApply] at hH
        obtain ⟨u, hu, hu1, hu2, hu3⟩ := proc_subs_corr R h2 H (mem_subs_of_mem_properSubs hH)
        exact ⟨u, by simp [properSubs, hu], hu1, hu2, hu3⟩
      · rw [h3, properSubs_affineApply] at hH
        obtain ⟨u, hu, hu1, hu2, hu3⟩ := proc_subs_corr L h1 H (mem_subs_of_mem_properSubs hH)
        exact ⟨u, by simp [properSubs, hu], hu1, hu2, hu3⟩
      · rw [h3] at hH
        simp only [properSubs, List.mem_append] at hH
        rcases hH with hH | hH
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ := proc_subs_corr L h1 H hH
          exact ⟨u, by simp [properSubs, hu], hu1, hu2, hu3⟩
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ := proc_subs_corr R h2 H hH
          exact ⟨u, by simp [properSubs, hu], hu1, hu2, hu3⟩

theorem reads_proc : ∀ (G : Formula K) (i : ℕ), (proc G).reads i ≤ G.reads i
  | const _, _ => le_rfl
  | leaf i a b, j => by unfold proc; split_ifs <;> simp [reads]
  | add α β L R, i => by
      unfold proc
      split_ifs
      · simp [reads]
      · exact le_trans (reads_combineAdd α β _ _ i)
          (Nat.add_le_add (reads_proc L i) (reads_proc R i))
  | mul α β L R, i => by
      unfold proc
      split_ifs
      · simp [reads]
      · exact le_trans (reads_combineMul α β _ _ i)
          (Nat.add_le_add (reads_proc L i) (reads_proc R i))

theorem leafVars_proc : ∀ (G : Formula K) (j : ℕ), j ∈ (proc G).leafVars → j ∈ G.leafVars
  | const _, _, h => h
  | leaf i a b, j, h => by
      unfold proc at h
      split_ifs at h
      · exact absurd h not_mem_leafVars_const
      · exact h
  | add α β L R, j, h => by
      unfold proc at h
      split_ifs at h
      · exact absurd h not_mem_leafVars_const
      · rcases mem_leafVars_combineAdd h with h' | h'
        · exact mem_leafVars_add.mpr (Or.inl (leafVars_proc L j h'))
        · exact mem_leafVars_add.mpr (Or.inr (leafVars_proc R j h'))
  | mul α β L R, j, h => by
      unfold proc at h
      split_ifs at h
      · exact absurd h not_mem_leafVars_const
      · rcases mem_leafVars_combineMul h with h' | h'
        · exact mem_leafVars_mul.mpr (Or.inl (leafVars_proc L j h'))
        · exact mem_leafVars_mul.mpr (Or.inr (leafVars_proc R j h'))

theorem toPoly_procIn (v : Formula K) : (procIn v).toPoly = v.toPoly := by
  cases v with
  | const c => rfl
  | leaf i a b => rfl
  | add α β L R =>
      simp only [procIn]
      rw [toPoly_combineAdd, toPoly_proc, toPoly_proc]
      rfl
  | mul α β L R =>
      simp only [procIn]
      rw [toPoly_combineMul, toPoly_proc, toPoly_proc]
      rfl

theorem readK_procIn {k : ℕ} {v : Formula K} (hk : v.ReadK k) : (procIn v).ReadK k := by
  intro i
  cases v with
  | const c => exact hk i
  | leaf j a b => exact hk i
  | add α β L R =>
      exact le_trans (reads_combineAdd α β _ _ i)
        (le_trans (Nat.add_le_add (reads_proc L i) (reads_proc R i)) (hk i))
  | mul α β L R =>
      exact le_trans (reads_combineMul α β _ _ i)
        (le_trans (Nat.add_le_add (reads_proc L i) (reads_proc R i)) (hk i))

theorem leafVars_procIn {v : Formula K} {j : ℕ} (h : j ∈ (procIn v).leafVars) : j ∈ v.leafVars := by
  cases v with
  | const c => exact h
  | leaf i a b => exact h
  | add α β L R =>
      rcases mem_leafVars_combineAdd h with h' | h'
      · exact mem_leafVars_add.mpr (Or.inl (leafVars_proc L j h'))
      · exact mem_leafVars_add.mpr (Or.inr (leafVars_proc R j h'))
  | mul α β L R =>
      rcases mem_leafVars_combineMul h with h' | h'
      · exact mem_leafVars_mul.mpr (Or.inl (leafVars_proc L j h'))
      · exact mem_leafVars_mul.mpr (Or.inr (leafVars_proc R j h'))

end ProcCorr

end Formula

end NexusPit
