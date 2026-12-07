import NexusPit.Mach3

/-!
NEXUS-PIT — NX-094 (6): ön işleme ve standart algoritma.

* `labels`, `uniq`: özgün etiketleri topla, tekrarları at (`L`); `n = |L|`.
* Değişkenler ardışık indislere taşınır: `F.relabel (L.idxOf ·)` (`pitStd_correct`).
* `kOf G n`: okuma sayılarının en büyüğü (sayılarak).
* `pitStd F`: standart algoritma (saf hâli); `pitStd_correct : pitStd F = true ↔ F.toPoly = 0`.
* `labelsM`, `uniqM`, `relabelM`, `kOfM`, `neffM`, `ptsM`, `replicateM`: aynı adımlar, bütün
  temel işlemlerin (karşılaştırma, kopyalama, dolaşma, hücre yazma) bedeliyle.
-/

namespace NexusPit

namespace Formula

section PreDefs

variable {K : Type*}

/-- Yaprak etiketleri (soldan sağa, tekrarlı). -/
def labels : Formula K → List ℕ
  | leaf i _ _ => [i]
  | const _ => []
  | add _ _ L R => labels L ++ labels R
  | mul _ _ L R => labels L ++ labels R

theorem labels_eq : ∀ F : Formula K, labels F = F.leafList.map Prod.snd
  | leaf _ _ _ => rfl
  | const _ => rfl
  | add _ _ L R => by
      simp [labels, leafList, labels_eq L, labels_eq R, List.map_map, Function.comp_def]
  | mul _ _ L R => by
      simp [labels, leafList, labels_eq L, labels_eq R, List.map_map, Function.comp_def]

theorem mem_labels {F : Formula K} {j : ℕ} : j ∈ labels F ↔ j ∈ F.leafVars := by
  rw [labels_eq, mem_leafVars']

theorem length_labels (F : Formula K) : (labels F).length = nLeaves F := by
  rw [labels_eq, List.length_map]
  rfl

/-- Tekrarları atarak biriktirme. -/
def uniq : List ℕ → List ℕ → List ℕ
  | acc, [] => acc
  | acc, j :: js => uniq (if j ∈ acc then acc else acc ++ [j]) js

theorem mem_uniq : ∀ (acc js : List ℕ) (j : ℕ), j ∈ uniq acc js ↔ j ∈ acc ∨ j ∈ js
  | acc, [], j => by simp [uniq]
  | acc, i :: js, j => by
      rw [uniq, mem_uniq]
      split_ifs with h
      · simp only [List.mem_cons]
        constructor
        · rintro (h1 | h1)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h1)
        · rintro (h1 | rfl | h1)
          · exact Or.inl h1
          · exact Or.inl h
          · exact Or.inr h1
      · simp only [List.mem_append, List.mem_cons]
        tauto

theorem length_uniq_le : ∀ (acc js : List ℕ), (uniq acc js).length ≤ acc.length + js.length
  | acc, [] => by simp [uniq]
  | acc, i :: js => by
      rw [uniq]
      have := length_uniq_le (if i ∈ acc then acc else acc ++ [i]) js
      split_ifs at this ⊢ <;> simp at this ⊢ <;> omega

theorem reads_le_nLeaves (i : ℕ) (G : Formula K) : G.reads i ≤ nLeaves G := by
  rw [reads_eq_countP]
  exact List.countP_le_length

theorem reads_eq_zero_of_not_mem {G : Formula K} {i : ℕ} (h : i ∉ G.leafVars) : G.reads i = 0 := by
  rw [reads_eq_countP, List.countP_eq_zero]
  intro u hu h'
  apply h
  exact mem_leafVars'.mpr (List.mem_map.mpr ⟨u, hu, by simpa using h'⟩)

theorem foldl_max_ge (f : ℕ → ℕ) : ∀ (l : List ℕ) (m : ℕ),
    m ≤ l.foldl (fun m i => max m (f i)) m ∧ ∀ i ∈ l, f i ≤ l.foldl (fun m i => max m (f i)) m
  | [], m => by simp
  | i :: l, m => by
      obtain ⟨h1, h2⟩ := foldl_max_ge f l (max m (f i))
      simp only [List.foldl_cons]
      refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
      intro i' hi'
      rcases List.mem_cons.mp hi' with rfl | hi'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 i' hi'

theorem foldl_max_le (f : ℕ → ℕ) (k : ℕ) : ∀ (l : List ℕ) (m : ℕ), m ≤ k → (∀ i ∈ l, f i ≤ k) →
    l.foldl (fun m i => max m (f i)) m ≤ k
  | [], m, hm, _ => by simpa using hm
  | i :: l, m, hm, hl => by
      simp only [List.foldl_cons]
      exact foldl_max_le f k l _ (max_le hm (hl i List.mem_cons_self))
        (fun i' hi' => hl i' (List.mem_cons_of_mem _ hi'))

/-- Okuma sayılarının en büyüğü (`[0, n)` üzerinde sayarak). -/
def kOf (G : Formula K) (n : ℕ) : ℕ := (List.range n).foldl (fun m i => max m (G.reads i)) 0

theorem readK_kOf (G : Formula K) (n : ℕ) (hV : ∀ j ∈ G.leafVars, j < n) :
    G.ReadK (kOf G n) := by
  intro i
  by_cases hi : i < n
  · exact (foldl_max_ge (fun i => G.reads i) (List.range n) 0).2 i (List.mem_range.mpr hi)
  · rw [reads_eq_zero_of_not_mem (fun h => hi (hV i h))]
    exact Nat.zero_le _

theorem kOf_le (G : Formula K) (n k : ℕ) (hk : G.ReadK k) : kOf G n ≤ k :=
  foldl_max_le _ k _ 0 (Nat.zero_le _) (fun i _ => hk i)

theorem kOf_le_nLeaves (G : Formula K) (n : ℕ) : kOf G n ≤ nLeaves G :=
  foldl_max_le _ _ _ 0 (Nat.zero_le _) (fun i _ => reads_le_nLeaves i G)

end PreDefs

section Std

/-- **Standart algoritma (saf hâli).** Etiketleri topla, ardışık indislere taşı, `k`'yı say,
`N_eff`'i doygun hesapla, özgün ağaçta PIT. -/
def pitStd (F : Formula ℚ) : Bool :=
  let L := uniq [] (labels F)
  let G := F.relabel (fun j => L.idxOf j)
  let k := kOf G L.length
  (prep3 k (neff k L.length - 1) L.length G (List.replicate L.length 0) []).zero

theorem std_vars (F : Formula ℚ) :
    ∀ j ∈ (F.relabel (fun j => (uniq [] (labels F)).idxOf j)).leafVars,
      j < (uniq [] (labels F)).length := by
  intro j hj
  obtain ⟨j', hj', rfl⟩ := mem_leafVars_relabel.mp hj
  exact List.idxOf_lt_length_of_mem ((mem_uniq [] _ j').mpr (Or.inr (mem_labels.mpr hj')))

/-- **Standart algoritmanın doğruluğu.** -/
theorem pitStd_correct (F : Formula ℚ) : pitStd F = true ↔ F.toPoly = 0 := by
  have hmem : ∀ j ∈ F.leafVars, j ∈ uniq [] (labels F) :=
    fun j hj => (mem_uniq [] _ j).mpr (Or.inr (mem_labels.mpr hj))
  have hinv : ∀ j ∈ F.leafVars,
      (uniq [] (labels F)).getD ((uniq [] (labels F)).idxOf j) 0 = j := by
    intro j hj
    have h := List.idxOf_lt_length_of_mem (hmem j hj)
    rw [List.getD_eq_getElem _ _ h, List.getElem_idxOf h]
  have I := prep3_spec (kOf _ (uniq [] (labels F)).length) _ (uniq [] (labels F)).length
    (budget_neff _ _) (F.relabel (fun j => (uniq [] (labels F)).idxOf j))
    (List.replicate (uniq [] (labels F)).length 0) [] (readK_kOf _ _ (std_vars F)) (std_vars F)
    (by simp) (by simp)
  unfold pitStd
  exact I.zero.trans (toPoly_relabel_eq_zero_iff _ (fun i => (uniq [] (labels F)).getD i 0) F hinv)

end Std

section PreM

/-- Etiket toplama, bedeliyle (sol listenin kopyalanması dahil). -/
def labelsM (mc : MCost) : Formula ℚ → List ℕ × ℕ
  | leaf i _ _ => ([i], mc.step + mc.lab i)
  | const _ => ([], mc.step)
  | add _ _ L R => ((labelsM mc L).fst ++ (labelsM mc R).fst,
      mc.step + (labelsM mc L).snd + (labelsM mc R).snd + (labelsM mc L).fst.length * mc.step)
  | mul _ _ L R => ((labelsM mc L).fst ++ (labelsM mc R).fst,
      mc.step + (labelsM mc L).snd + (labelsM mc R).snd + (labelsM mc L).fst.length * mc.step)

theorem labelsM_fst (mc : MCost) : ∀ F : Formula ℚ, (labelsM mc F).fst = labels F
  | leaf _ _ _ => rfl
  | const _ => rfl
  | add _ _ L R => by simp [labelsM, labels, labelsM_fst mc L, labelsM_fst mc R]
  | mul _ _ L R => by simp [labelsM, labels, labelsM_fst mc L, labelsM_fst mc R]

/-- Üyelik taraması (listenin tamamı). -/
def memCost (mc : MCost) (j : ℕ) (acc : List ℕ) : ℕ := (acc.map (fun e => mc.cmp j e + mc.step)).sum

/-- Tekrar atma, bedeliyle. -/
def uniqM (mc : MCost) : List ℕ → List ℕ → List ℕ × ℕ
  | acc, [] => (acc, mc.step)
  | acc, j :: js =>
      ((uniqM mc (if j ∈ acc then acc else acc ++ [j]) js).fst,
        memCost mc j acc + (if j ∈ acc then 0 else (acc.length + 1) * mc.step + mc.lab j) +
          mc.step + (uniqM mc (if j ∈ acc then acc else acc ++ [j]) js).snd)

theorem uniqM_fst (mc : MCost) : ∀ acc js : List ℕ, (uniqM mc acc js).fst = uniq acc js
  | acc, [] => rfl
  | acc, j :: js => by simp only [uniqM, uniq, uniqM_fst mc _ js]

/-- İndis bulma bedeli: tam tarama + indisin yazılması. -/
def idxCost (mc : MCost) (L : List ℕ) (j : ℕ) : ℕ := memCost mc j L + mc.cons (L.idxOf j)

/-- Ardışık indislere taşıma, bedeliyle. -/
def relabelM (mc : MCost) (L : List ℕ) : Formula ℚ → Formula ℚ × ℕ
  | leaf i a b => (leaf (L.idxOf i) a b, mc.step + idxCost mc L i)
  | const c => (const c, mc.step)
  | add α β F₁ F₂ => (add α β (relabelM mc L F₁).fst (relabelM mc L F₂).fst,
      mc.step + (relabelM mc L F₁).snd + (relabelM mc L F₂).snd)
  | mul α β F₁ F₂ => (mul α β (relabelM mc L F₁).fst (relabelM mc L F₂).fst,
      mc.step + (relabelM mc L F₁).snd + (relabelM mc L F₂).snd)

theorem relabelM_fst (mc : MCost) (L : List ℕ) : ∀ F : Formula ℚ,
    (relabelM mc L F).fst = F.relabel (fun j => L.idxOf j)
  | leaf _ _ _ => rfl
  | const _ => rfl
  | add _ _ F₁ F₂ => by simp [relabelM, relabel, relabelM_fst mc L F₁, relabelM_fst mc L F₂]
  | mul _ _ F₁ F₂ => by simp [relabelM, relabel, relabelM_fst mc L F₁, relabelM_fst mc L F₂]

/-- Bir değişkenin okuma sayısı, bedeliyle. -/
def readsM (mc : MCost) (i : ℕ) : Formula ℚ → ℕ × ℕ
  | leaf j _ _ => (if j = i then 1 else 0, mc.step + mc.cmp i j)
  | const _ => (0, mc.step)
  | add _ _ L R => ((readsM mc i L).fst + (readsM mc i R).fst,
      mc.step + mc.nadd (readsM mc i L).fst (readsM mc i R).fst + (readsM mc i L).snd +
        (readsM mc i R).snd)
  | mul _ _ L R => ((readsM mc i L).fst + (readsM mc i R).fst,
      mc.step + mc.nadd (readsM mc i L).fst (readsM mc i R).fst + (readsM mc i L).snd +
        (readsM mc i R).snd)

theorem readsM_fst (mc : MCost) (i : ℕ) : ∀ G : Formula ℚ, (readsM mc i G).fst = G.reads i
  | leaf _ _ _ => rfl
  | const _ => rfl
  | add _ _ L R => by simp [readsM, reads, readsM_fst mc i L, readsM_fst mc i R]
  | mul _ _ L R => by simp [readsM, reads, readsM_fst mc i L, readsM_fst mc i R]

/-- En büyük okuma sayısı, bedeliyle. -/
def kOfAux (mc : MCost) (G : Formula ℚ) : List ℕ → ℕ → ℕ × ℕ
  | [], m => (m, mc.step)
  | i :: l, m => ((kOfAux mc G l (max m (readsM mc i G).fst)).fst,
      (readsM mc i G).snd + mc.cmp m (readsM mc i G).fst + mc.step +
        (kOfAux mc G l (max m (readsM mc i G).fst)).snd)

theorem kOfAux_fst (mc : MCost) (G : Formula ℚ) : ∀ (l : List ℕ) (m : ℕ),
    (kOfAux mc G l m).fst = l.foldl (fun m i => max m (G.reads i)) m
  | [], m => rfl
  | i :: l, m => by simp only [kOfAux, List.foldl_cons, readsM_fst, kOfAux_fst mc G l]

/-- `k`, bedeliyle. -/
def kOfM (mc : MCost) (G : Formula ℚ) (n : ℕ) : ℕ × ℕ := kOfAux mc G (List.range n) 0

theorem kOfM_fst (mc : MCost) (G : Formula ℚ) (n : ℕ) : (kOfM mc G n).fst = kOf G n :=
  kOfAux_fst mc G _ 0

/-- `N_eff`, bedeliyle: her doygun yinelemede `≤ n+1` iki sayının çarpımı ve sonucun tavanla
karşılaştırılması (bedel bu işlenen sınırlarında yazılır). -/
def neffM (mc : MCost) (k n : ℕ) : ℕ × ℕ :=
  (neff k n, (satNKC k (n + 1)).snd * (mc.nmul (n + 1) (n + 1) +
    mc.cmp ((n + 1) * (n + 1)) (n + 1)) + mc.step)

/-- Vuruş noktaları, bedeliyle. -/
def ptsM (mc : MCost) (k : ℕ) : ℕ → ℕ → List (List ℕ) × ℕ
  | 0, _ => ([[]], mc.step)
  | m + 1, 0 => ((ptsM mc k m 0).fst.map (0 :: ·),
      (ptsM mc k m 0).snd + (ptsM mc k m 0).fst.length * (mc.cons 0 + mc.step) + mc.step)
  | m + 1, b' + 1 =>
      ((ptsM mc k m (b' + 1)).fst.map (0 :: ·) ++
          (List.range k).flatMap (fun a => (ptsM mc k m b').fst.map ((a + 1) :: ·)),
        (ptsM mc k m (b' + 1)).snd + (ptsM mc k m (b' + 1)).fst.length * (mc.cons 0 + mc.step) +
          (ptsM mc k m b').snd + ((List.range k).map (fun a =>
            (ptsM mc k m b').fst.length * (mc.cons (a + 1) + mc.step))).sum +
          ((ptsM mc k m (b' + 1)).fst.length + 1) * mc.step + mc.step)

theorem ptsM_fst (mc : MCost) (k : ℕ) : ∀ m b, (ptsM mc k m b).fst = pts k m b
  | 0, _ => rfl
  | m + 1, 0 => by simp [ptsM, pts, ptsM_fst mc k m 0]
  | m + 1, b' + 1 => by simp [ptsM, pts, ptsM_fst mc k m (b' + 1), ptsM_fst mc k m b']

/-- Başlangıç noktası (sıfırlar), bedeliyle. -/
def replicateM (mc : MCost) (n : ℕ) : List ℕ × ℕ :=
  (List.replicate n 0, n * (mc.cons 0 + mc.step) + mc.step)

/-- **Standart makine algoritması**, bütün temel işlemlerin bedeliyle. -/
def pitM (mc : MCost) (F : Formula ℚ) : Bool × ℕ :=
  let lb := labelsM mc F
  let U := uniqM mc [] lb.fst
  let G := relabelM mc U.fst F
  let K := kOfM mc G.fst U.fst.length
  let N := neffM mc K.fst U.fst.length
  let P := ptsM mc K.fst U.fst.length (N.fst - 1)
  let Z := replicateM mc U.fst.length
  let r := prepM mc P.fst G.fst Z.fst []
  (r.fst.zero, lb.snd + U.snd + G.snd + K.snd + N.snd + P.snd + Z.snd + r.snd + mc.step)

/-- **Uygulanan makine algoritmasının sonucu standart algoritmanınkidir**
(her maliyet modelinde). -/
theorem pitM_fst (mc : MCost) (F : Formula ℚ) : (pitM mc F).fst = pitStd F := by
  unfold pitM pitStd
  simp only [labelsM_fst, uniqM_fst, relabelM_fst, kOfM_fst, neffM, ptsM_fst, replicateM,
    prepM_fst]

/-- **Doğruluk (makine).** -/
theorem pitM_correct (mc : MCost) (F : Formula ℚ) : (pitM mc F).fst = true ↔ F.toPoly = 0 := by
  rw [pitM_fst]
  exact pitStd_correct F

end PreM

end Formula

end NexusPit
