import NexusPit.Chain
import NexusPit.Kron
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MvPolynomial.Supported

/-!
NEXUS-PIT — NX-092 madde 10 (yuva temsili).

Yuva matrisleri `P : σ → Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)`, hepsinin `(2,2)` girdisi 1
(`Unit11`). `Rep P S`, `S` yuvalarındaki Kronecker girdilerinin (`S` dışında indeks 1)
`K`-doğrusal açılımıdır; yani `⊗_{τ ∈ S} P τ` üzerindeki sabit katsayılı doğrusal işlevsellerin
değerleri. `(2,2)` girdisi 1 olduğundan `S` dışındaki yuvalar "ε = 1" ile etkisizdir
(madde 10.10).

* `one_mem_Rep`, `C_mem_Rep`: sabitler temsil edilir.
* `Rep_mono`: yuva kümesi büyürse temsil korunur.
* `Rep_mul`: ayrık yuva kümelerindeki iki temsilin çarpımı birleşimde temsil edilir
  (dallanmada ε hilesi, madde 10.9).
* `entry_mem_Rep`: bir yuvanın girdisi temsil edilir.
* `Rep_congr`: `S` üzerinde aynı olan yuva aileleri aynı temsili verir.
* `exists_coeff_of_mem_Rep`: temsil, sabit katsayılı açık bir doğrusal birleşimdir.
-/

namespace NexusPit

open MvPolynomial Matrix

section Rep

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `S` dışındaki yuvalarda indeksi 1'e sabitler. -/
def fixOut (S : Finset σ) (i : σ → Fin 2) : σ → Fin 2 := fun τ => if τ ∈ S then i τ else 1

/-- Bütün yuva matrislerinin `(2,2)` girdisi 1. -/
def Unit11 (P : σ → Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)) : Prop := ∀ τ, P τ 1 1 = 1

/-- `S` yuvalarındaki Kronecker girdilerinin `K`-doğrusal açılımı. -/
noncomputable def Rep (P : σ → Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)) (S : Finset σ) :
    Submodule K (MvPolynomial ℕ K) :=
  Submodule.span K
    (Set.range fun q : (σ → Fin 2) × (σ → Fin 2) => piKron P (fixOut S q.1) (fixOut S q.2))

variable {P : σ → Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)}

theorem gen_mem_Rep (S : Finset σ) (i i' : σ → Fin 2) :
    piKron P (fixOut S i) (fixOut S i') ∈ Rep P S :=
  Submodule.subset_span ⟨(i, i'), rfl⟩

theorem one_mem_Rep (h : Unit11 P) (S : Finset σ) : (1 : MvPolynomial ℕ K) ∈ Rep P S := by
  have hg := gen_mem_Rep (P := P) S (fun _ => 1) (fun _ => 1)
  have e : piKron P (fixOut S fun _ => 1) (fixOut S fun _ => 1) = 1 := by
    rw [piKron_apply]
    refine Finset.prod_eq_one (fun τ _ => ?_)
    simp only [fixOut, ite_self]
    exact h τ
  rwa [e] at hg

theorem C_mem_Rep (h : Unit11 P) (S : Finset σ) (a : K) : C a ∈ Rep P S := by
  rw [show (C a : MvPolynomial ℕ K) = a • (1 : MvPolynomial ℕ K) by
    rw [smul_eq_C_mul, mul_one]]
  exact Submodule.smul_mem _ a (one_mem_Rep h S)

theorem C_mul_mem_Rep {S : Finset σ} {x : MvPolynomial ℕ K} (hx : x ∈ Rep P S) (a : K) :
    C a * x ∈ Rep P S := by
  rw [C_mul']
  exact Submodule.smul_mem _ a hx

theorem Rep_mono {S S' : Finset σ} (hS : S ⊆ S') : Rep P S ≤ Rep P S' := by
  rw [Rep, Submodule.span_le]
  rintro _ ⟨⟨i, i'⟩, rfl⟩
  have e : ∀ j : σ → Fin 2, fixOut S j = fixOut S' (fixOut S j) := by
    intro j
    funext τ
    simp only [fixOut]
    by_cases h1 : τ ∈ S
    · simp [h1, hS h1]
    · simp [h1]
  simp only
  rw [e i, e i']
  exact gen_mem_Rep S' _ _

/-- **Ayrık yuvalarda temsillerin çarpımı.** -/
theorem Rep_mul (h : Unit11 P) {S₁ S₂ : Finset σ} (hd : Disjoint S₁ S₂)
    {a b : MvPolynomial ℕ K} (ha : a ∈ Rep P S₁) (hb : b ∈ Rep P S₂) :
    a * b ∈ Rep P (S₁ ∪ S₂) := by
  have hmul : Rep P S₁ * Rep P S₂ ≤ Rep P (S₁ ∪ S₂) := by
    rw [Rep, Rep, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨i, i'⟩, rfl⟩, _, ⟨⟨j, j'⟩, rfl⟩, rfl⟩
    let k : σ → Fin 2 := fun τ => if τ ∈ S₁ then i τ else j τ
    let k' : σ → Fin 2 := fun τ => if τ ∈ S₁ then i' τ else j' τ
    have e : piKron P (fixOut S₁ i) (fixOut S₁ i') * piKron P (fixOut S₂ j) (fixOut S₂ j') =
        piKron P (fixOut (S₁ ∪ S₂) k) (fixOut (S₁ ∪ S₂) k') := by
      simp only [piKron_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun τ _ => ?_)
      by_cases h1 : τ ∈ S₁
      · have h2 : τ ∉ S₂ := Finset.disjoint_left.mp hd h1
        simp [fixOut, k, k', h1, h2, h τ]
      · by_cases h2 : τ ∈ S₂
        · simp [fixOut, k, k', h1, h2, h τ]
        · simp [fixOut, k, k', h1, h2, h τ]
    simp only
    rw [e]
    exact gen_mem_Rep _ _ _
  exact hmul (Submodule.mul_mem_mul ha hb)

/-- **Bir yuvanın girdisi temsil edilir.** -/
theorem entry_mem_Rep (h : Unit11 P) {S : Finset σ} {τ : σ} (hτ : τ ∈ S) (a a' : Fin 2) :
    P τ a a' ∈ Rep P S := by
  have hg := gen_mem_Rep (P := P) S (Function.update (fun _ => 1) τ a)
    (Function.update (fun _ => 1) τ a')
  have e : piKron P (fixOut S (Function.update (fun _ => 1) τ a))
      (fixOut S (Function.update (fun _ => 1) τ a')) = P τ a a' := by
    rw [piKron_apply, Finset.prod_eq_single τ]
    · simp [fixOut, hτ]
    · intro τ' _ hne
      by_cases h1 : τ' ∈ S
      · simp [fixOut, h1, Function.update_of_ne hne, h τ']
      · simp [fixOut, h1, h τ']
    · intro hn
      exact absurd (Finset.mem_univ τ) hn
  rwa [e] at hg

/-- **Aynı yuva matrisleri aynı temsili verir.** -/
theorem Rep_congr {P' : σ → Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)} (h : Unit11 P)
    (h' : Unit11 P') {S : Finset σ} (hS : ∀ τ ∈ S, P τ = P' τ) : Rep P S = Rep P' S := by
  have e : ∀ q : (σ → Fin 2) × (σ → Fin 2),
      piKron P (fixOut S q.1) (fixOut S q.2) = piKron P' (fixOut S q.1) (fixOut S q.2) := by
    intro q
    simp only [piKron_apply]
    refine Finset.prod_congr rfl (fun τ _ => ?_)
    by_cases h1 : τ ∈ S
    · rw [hS τ h1]
    · simp [fixOut, h1, h τ, h' τ]
  simp only [Rep]
  congr 1
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, (e q).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q, e q⟩

/-- **Temsil açık bir doğrusal birleşimdir.** -/
theorem exists_coeff_of_mem_Rep {S : Finset σ} {x : MvPolynomial ℕ K} (hx : x ∈ Rep P S) :
    ∃ c : (σ → Fin 2) × (σ → Fin 2) → K,
      x = ∑ q, C (c q) * piKron P (fixOut S q.1) (fixOut S q.2) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  refine ⟨c, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [smul_eq_C_mul]

end Rep

section Steps

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem unit11_of_bottom {P : σ → Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)}
    (h : ∀ τ, P τ 1 0 = 0 ∧ P τ 1 1 = 1) : Unit11 P := fun τ => (h τ).2

/-- **Zincir adımı.** Düğüm matrisi `M` (alt satırı `(0,1)`) yuva `s0`'a girer (`s0 = none` ise
sabittir ve işlevsele emilir, madde 10.7). Çocuğun temsilinden düğümün temsili çıkar. -/
theorem chain_step {Pc P : σ → Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)}
    {M : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)} {s0 : Option σ}
    (hP : ∀ τ, P τ = (if s0 = some τ then M else 1) * Pc τ)
    (hbc : ∀ τ, Pc τ 1 0 = 0 ∧ Pc τ 1 1 = 1) (hMb : M 1 0 = 0 ∧ M 1 1 = 1)
    {Sc : Finset σ} {q p : MvPolynomial ℕ K} (hrep : q ∈ Rep Pc Sc)
    (hact : ∀ τ, s0 = some τ → ∃ V : Fin 2 → MvPolynomial ℕ K,
      (∀ a, V a ∈ Rep Pc (Sc.erase τ)) ∧ Pc τ *ᵥ V = ![q, 1])
    (hvec : M *ᵥ ![q, 1] = ![p, 1])
    (hconst : s0 = none → (∃ a, M 0 0 = C a) ∧ ∃ b, M 0 1 = C b) :
    (∀ τ, P τ 1 0 = 0 ∧ P τ 1 1 = 1) ∧ p ∈ Rep P (s0.toFinset ∪ Sc) ∧
      ∀ τ, s0 = some τ → ∃ V : Fin 2 → MvPolynomial ℕ K,
        (∀ a, V a ∈ Rep P ((s0.toFinset ∪ Sc).erase τ)) ∧ P τ *ᵥ V = ![p, 1] := by
  have hb : ∀ τ, P τ 1 0 = 0 ∧ P τ 1 1 = 1 := by
    intro τ
    rw [hP τ]
    apply Formula.bottom_mul _ _ _ (hbc τ)
    split_ifs
    · exact hMb
    · simp
  refine ⟨hb, ?_⟩
  have hU := unit11_of_bottom hb
  have hUc := unit11_of_bottom hbc
  cases s0 with
  | none =>
    have hPeq : P = Pc := funext fun τ => by rw [hP τ]; simp
    obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩⟩ := hconst rfl
    have hp : p = C a * q + C b := by
      have h0 : (M *ᵥ ![q, 1]) 0 = M 0 0 * q + M 0 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have := congrFun hvec 0
      rw [h0, ha, hb'] at this
      simpa using this.symm
    refine ⟨?_, fun τ h => absurd h (by simp)⟩
    rw [hPeq, hp]
    simp only [Option.toFinset_none, Finset.empty_union]
    exact Submodule.add_mem _ (C_mul_mem_Rep hrep a) (C_mem_Rep hUc _ b)
  | some τ =>
    obtain ⟨V, hVrep, hVvec⟩ := hact τ rfl
    have hPτ : P τ = M * Pc τ := by rw [hP τ]; simp
    have hPV : P τ *ᵥ V = ![p, 1] := by
      rw [hPτ, ← Matrix.mulVec_mulVec, hVvec, hvec]
    have hcong : Rep Pc (Sc.erase τ) = Rep P (Sc.erase τ) := by
      refine Rep_congr hUc hU (fun τ' hτ' => ?_)
      have hne : τ' ≠ τ := Finset.ne_of_mem_erase hτ'
      rw [hP τ']
      simp [Ne.symm hne]
    have hVrep' : ∀ a, V a ∈ Rep P ((({τ} : Finset σ) ∪ Sc).erase τ) := by
      intro a
      have := hVrep a
      rw [hcong] at this
      exact Rep_mono (fun x hx => by
        rw [Finset.mem_erase] at hx ⊢
        exact ⟨hx.1, Finset.mem_union_right _ hx.2⟩) this
    simp only [Option.toFinset_some]
    refine ⟨?_, fun τ' h => ?_⟩
    · have hp : p = ∑ a, P τ 0 a * V a := by
        have := congrFun hPV 0
        simp only [Matrix.mulVec, dotProduct] at this
        simpa using this.symm
      rw [hp]
      refine Submodule.sum_mem _ (fun a _ => ?_)
      have hmem := Rep_mul hU (S₁ := {τ}) (S₂ := (({τ} : Finset σ) ∪ Sc).erase τ)
        (by simp) (entry_mem_Rep hU (Finset.mem_singleton_self τ) 0 a) (hVrep' a)
      refine Rep_mono (fun x hx => ?_) hmem
      rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨_, hx⟩
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · exact hx
    · cases h
      exact ⟨V, hVrep', hPV⟩

/-- **Dallanma adımı.** İki çocuğun yuvaları ayrık; çocukların temsilleri birleşik yuva
ailesinde de geçerlidir ve çarpımları temsil edilir (ε hilesi, madde 10.9). -/
theorem branch_step {PL PR P : σ → Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)}
    (hP : ∀ τ, P τ = PL τ * PR τ) (hbL : ∀ τ, PL τ 1 0 = 0 ∧ PL τ 1 1 = 1)
    (hbR : ∀ τ, PR τ 1 0 = 0 ∧ PR τ 1 1 = 1) {SL SR : Finset σ} (hd : Disjoint SL SR)
    (hnL : ∀ τ, τ ∉ SL → PL τ = 1) (hnR : ∀ τ, τ ∉ SR → PR τ = 1)
    {qL qR : MvPolynomial ℕ K} (hL : qL ∈ Rep PL SL) (hR : qR ∈ Rep PR SR) :
    (∀ τ, P τ 1 0 = 0 ∧ P τ 1 1 = 1) ∧ qL ∈ Rep P (SL ∪ SR) ∧ qR ∈ Rep P (SL ∪ SR) ∧
      qL * qR ∈ Rep P (SL ∪ SR) := by
  have hb : ∀ τ, P τ 1 0 = 0 ∧ P τ 1 1 = 1 := fun τ => by
    rw [hP τ]
    exact Formula.bottom_mul _ _ (hbL τ) (hbR τ)
  have hU := unit11_of_bottom hb
  have hL' : qL ∈ Rep P SL := by
    rw [← Rep_congr (unit11_of_bottom hbL) hU (fun τ hτ => by
      rw [hP τ, hnR τ (Finset.disjoint_left.mp hd hτ), Matrix.mul_one])]
    exact hL
  have hR' : qR ∈ Rep P SR := by
    rw [← Rep_congr (unit11_of_bottom hbR) hU (fun τ hτ => by
      rw [hP τ, hnL τ (Finset.disjoint_right.mp hd hτ), Matrix.one_mul])]
    exact hR
  exact ⟨hb, Rep_mono Finset.subset_union_left hL', Rep_mono Finset.subset_union_right hR',
    Rep_mul hU hd hL' hR'⟩

end Steps

namespace Formula

section FormulaRep

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem addMat_mulVec (α β : K) (s q : MvPolynomial ℕ K) :
    addMat α β s *ᵥ ![q, 1] = ![C α * (q + s) + C β, 1] := by
  funext i
  fin_cases i <;> simp [addMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem mulMat_mulVec (α β : K) (s q : MvPolynomial ℕ K) :
    mulMat α β s *ᵥ ![q, 1] = ![C α * (q * s) + C β, 1] := by
  funext i
  fin_cases i <;> simp [mulMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem addMat_bottom (α β : K) (s : MvPolynomial ℕ K) :
    addMat α β s 1 0 = 0 ∧ addMat α β s 1 1 = 1 := by simp [addMat]

theorem mulMat_bottom (α β : K) (s : MvPolynomial ℕ K) :
    mulMat α β s 1 0 = 0 ∧ mulMat α β s 1 1 = 1 := by simp [mulMat]

theorem addMat_const (α β a : K) :
    (∃ x, addMat α β (C a) 0 0 = C x) ∧ ∃ y, addMat α β (C a) 0 1 = C y :=
  ⟨⟨α, by simp [addMat]⟩, ⟨α * a + β, by simp [addMat]⟩⟩

theorem mulMat_const (α β a : K) :
    (∃ x, mulMat α β (C a) 0 0 = C x) ∧ ∃ y, mulMat α β (C a) 0 1 = C y :=
  ⟨⟨α * a, by simp [mulMat]⟩, ⟨β, by simp [mulMat]⟩⟩

variable (U : List Bool → Prop) [DecidablePred U] (slot : List Bool → Option σ)

/-- Düğüm `c`'nin `τ` yuvasına katkısı: yuvası `τ` ise `M`, değilse birim matris. -/
noncomputable def gateIn (c : List Bool) (M : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K))
    (τ : σ) : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K) :=
  if slot c = some τ then M else 1

/-- **Yuva matrisleri.** Alt ağaçtaki (omurga birleşimi `U` üzerindeki) zincir düğümlerinin
matrisleri, yuvalarına zincir sırasıyla çarpılır; dallanmada iki çocuğun yuvaları birleşir. -/
noncomputable def slotProd :
    Formula K → List Bool → σ → Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)
  | add α β L R, c, τ =>
      if U (c ++ [false]) then
        if U (c ++ [true]) then slotProd L (c ++ [false]) τ * slotProd R (c ++ [true]) τ
        else gateIn slot c (addMat α β R.toPoly) τ * slotProd L (c ++ [false]) τ
      else if U (c ++ [true]) then
        gateIn slot c (addMat α β L.toPoly) τ * slotProd R (c ++ [true]) τ
      else 1
  | mul α β L R, c, τ =>
      if U (c ++ [false]) then
        if U (c ++ [true]) then slotProd L (c ++ [false]) τ * slotProd R (c ++ [true]) τ
        else gateIn slot c (mulMat α β R.toPoly) τ * slotProd L (c ++ [false]) τ
      else if U (c ++ [true]) then
        gateIn slot c (mulMat α β L.toPoly) τ * slotProd R (c ++ [true]) τ
      else 1
  | _, _, _ => 1

/-- Alt ağaçta kullanılan yuvalar. -/
def used : Formula K → List Bool → Finset σ
  | add _ _ L R, c =>
      if U (c ++ [false]) then
        if U (c ++ [true]) then used L (c ++ [false]) ∪ used R (c ++ [true])
        else (slot c).toFinset ∪ used L (c ++ [false])
      else if U (c ++ [true]) then (slot c).toFinset ∪ used R (c ++ [true])
      else ∅
  | mul _ _ L R, c =>
      if U (c ++ [false]) then
        if U (c ++ [true]) then used L (c ++ [false]) ∪ used R (c ++ [true])
        else (slot c).toFinset ∪ used L (c ++ [false])
      else if U (c ++ [true]) then (slot c).toFinset ∪ used R (c ++ [true])
      else ∅
  | _, _ => ∅

/-- Etkin yuva: zincir düğümünde (U'da tam bir çocuk) düğümün yuvası, değilse yok. -/
def activeSlot : Formula K → List Bool → Option σ
  | add _ _ _ _, c =>
      if U (c ++ [false]) then (if U (c ++ [true]) then none else slot c)
      else (if U (c ++ [true]) then slot c else none)
  | mul _ _ _ _, c =>
      if U (c ++ [false]) then (if U (c ++ [true]) then none else slot c)
      else (if U (c ++ [true]) then slot c else none)
  | _, _ => none

/-- Zincir bağı: düğüm yuvası `τ` ise çocuğun etkin yuvası `τ`'dır ya da `τ` çocuğun alt
ağacında kullanılmaz (yuva değişimi, birim matris ekleme). -/
def LinkOK (c : List Bool) (G : Formula K) (c' : List Bool) : Prop :=
  ∀ τ, slot c = some τ → activeSlot U slot G c' = some τ ∨ τ ∉ used U slot G c'

/-- **Yerel koşullar.** Dallanmada yuvalar ayrık; zincirde emilen düğümün yan alt ağacı sabit ve
zincir bağı sağlanır; omurga ucu sabit (madde 10.1: uçlar temizlenmiş). -/
def Good : Formula K → List Bool → Prop
  | add α β L R, c =>
      if U (c ++ [false]) then
        if U (c ++ [true]) then Good L (c ++ [false]) ∧ Good R (c ++ [true]) ∧
            Disjoint (used U slot L (c ++ [false])) (used U slot R (c ++ [true]))
        else Good L (c ++ [false]) ∧ (slot c = none → ∃ a, R.toPoly = C a) ∧
            LinkOK U slot c L (c ++ [false])
      else if U (c ++ [true]) then
        Good R (c ++ [true]) ∧ (slot c = none → ∃ a, L.toPoly = C a) ∧
            LinkOK U slot c R (c ++ [true])
      else ∃ a, (add α β L R).toPoly = C a
  | mul α β L R, c =>
      if U (c ++ [false]) then
        if U (c ++ [true]) then Good L (c ++ [false]) ∧ Good R (c ++ [true]) ∧
            Disjoint (used U slot L (c ++ [false])) (used U slot R (c ++ [true]))
        else Good L (c ++ [false]) ∧ (slot c = none → ∃ a, R.toPoly = C a) ∧
            LinkOK U slot c L (c ++ [false])
      else if U (c ++ [true]) then
        Good R (c ++ [true]) ∧ (slot c = none → ∃ a, L.toPoly = C a) ∧
            LinkOK U slot c R (c ++ [true])
      else ∃ a, (mul α β L R).toPoly = C a
  | leaf i a b, _ => ∃ e, (leaf i a b).toPoly = C e
  | const _, _ => True

omit [Fintype σ] in
theorem gateIn_bottom (c : List Bool) (M : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)) (τ : σ)
    (hM : M 1 0 = 0 ∧ M 1 1 = 1) :
    gateIn slot c M τ 1 0 = 0 ∧ gateIn slot c M τ 1 1 = 1 := by
  unfold gateIn
  split_ifs
  · exact hM
  · simp

omit [Fintype σ] in
theorem slotProd_bottom : ∀ (G : Formula K) (c : List Bool) (τ : σ),
    slotProd U slot G c τ 1 0 = 0 ∧ slotProd U slot G c τ 1 1 = 1
  | add α β L R, c, τ => by
      have hL := slotProd_bottom L (c ++ [false]) τ
      have hR := slotProd_bottom R (c ++ [true]) τ
      simp only [slotProd]
      split_ifs
      · exact bottom_mul _ _ hL hR
      · exact bottom_mul _ _ (gateIn_bottom slot c _ τ (addMat_bottom _ _ _)) hL
      · exact bottom_mul _ _ (gateIn_bottom slot c _ τ (addMat_bottom _ _ _)) hR
      · simp
  | mul α β L R, c, τ => by
      have hL := slotProd_bottom L (c ++ [false]) τ
      have hR := slotProd_bottom R (c ++ [true]) τ
      simp only [slotProd]
      split_ifs
      · exact bottom_mul _ _ hL hR
      · exact bottom_mul _ _ (gateIn_bottom slot c _ τ (mulMat_bottom _ _ _)) hL
      · exact bottom_mul _ _ (gateIn_bottom slot c _ τ (mulMat_bottom _ _ _)) hR
      · simp
  | leaf _ _ _, _, _ => by simp [slotProd]
  | const _, _, _ => by simp [slotProd]

omit [Fintype σ] in
theorem gateIn_of_ne (c : List Bool) (M : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)) (τ : σ)
    (h : τ ∉ (slot c).toFinset) : gateIn slot c M τ = 1 := by
  unfold gateIn
  rw [ite_eq_right_iff]
  intro e
  exact absurd (by simp [e]) h

omit [Fintype σ] in
theorem slotProd_of_not_used : ∀ (G : Formula K) (c : List Bool) (τ : σ),
    τ ∉ used U slot G c → slotProd U slot G c τ = 1
  | add α β L R, c, τ, h => by
      simp only [used] at h
      simp only [slotProd]
      split_ifs at h ⊢
      · rw [Finset.mem_union, not_or] at h
        rw [slotProd_of_not_used L _ τ h.1, slotProd_of_not_used R _ τ h.2, Matrix.one_mul]
      · rw [Finset.mem_union, not_or] at h
        rw [slotProd_of_not_used L _ τ h.2, Matrix.mul_one, gateIn_of_ne slot c _ τ h.1]
      · rw [Finset.mem_union, not_or] at h
        rw [slotProd_of_not_used R _ τ h.2, Matrix.mul_one, gateIn_of_ne slot c _ τ h.1]
      · rfl
  | mul α β L R, c, τ, h => by
      simp only [used] at h
      simp only [slotProd]
      split_ifs at h ⊢
      · rw [Finset.mem_union, not_or] at h
        rw [slotProd_of_not_used L _ τ h.1, slotProd_of_not_used R _ τ h.2, Matrix.one_mul]
      · rw [Finset.mem_union, not_or] at h
        rw [slotProd_of_not_used L _ τ h.2, Matrix.mul_one, gateIn_of_ne slot c _ τ h.1]
      · rw [Finset.mem_union, not_or] at h
        rw [slotProd_of_not_used R _ τ h.2, Matrix.mul_one, gateIn_of_ne slot c _ τ h.1]
      · rfl
  | leaf _ _ _, _, _, _ => rfl
  | const _, _, _, _ => rfl

/-- Zincir bağından çocuğun etkin yuva temsili (gerekirse birim matris eklenerek). -/
theorem act_of_link {G : Formula K} {c c' : List Bool}
    (rG : G.toPoly ∈ Rep (slotProd U slot G c') (used U slot G c'))
    (aG : ∀ τ, activeSlot U slot G c' = some τ → ∃ V : Fin 2 → MvPolynomial ℕ K,
      (∀ a, V a ∈ Rep (slotProd U slot G c') ((used U slot G c').erase τ)) ∧
      slotProd U slot G c' τ *ᵥ V = ![G.toPoly, 1])
    (hlink : LinkOK U slot c G c') :
    ∀ τ, slot c = some τ → ∃ V : Fin 2 → MvPolynomial ℕ K,
      (∀ a, V a ∈ Rep (slotProd U slot G c') ((used U slot G c').erase τ)) ∧
      slotProd U slot G c' τ *ᵥ V = ![G.toPoly, 1] := by
  intro τ hτ
  rcases hlink τ hτ with ha | hn
  · exact aG τ ha
  · refine ⟨![G.toPoly, 1], fun a => ?_, ?_⟩
    · rw [Finset.erase_eq_of_notMem hn]
      fin_cases a
      · simpa using rG
      · simpa using one_mem_Rep (unit11_of_bottom (slotProd_bottom U slot G c')) _
    · rw [slotProd_of_not_used U slot G c' τ hn, Matrix.one_mulVec]

/-- **Temsil teoremi (madde 10.6–10.11).** Yerel koşullar sağlanırsa alt formülün polinomu, yuva
matrislerinin Kronecker girdilerinin sabit katsayılı doğrusal birleşimidir; zincir düğümünde
ayrıca `(p, 1)ᵀ = P_τ · V` (etkin yuva). -/
theorem rep : ∀ (G : Formula K) (c : List Bool), Good U slot G c →
    G.toPoly ∈ Rep (slotProd U slot G c) (used U slot G c) ∧
    ∀ τ, activeSlot U slot G c = some τ → ∃ V : Fin 2 → MvPolynomial ℕ K,
      (∀ a, V a ∈ Rep (slotProd U slot G c) ((used U slot G c).erase τ)) ∧
      slotProd U slot G c τ *ᵥ V = ![G.toPoly, 1]
  | add α β L R, c, hG => by
      have ihL := rep L (c ++ [false])
      have ihR := rep R (c ++ [true])
      have bL := slotProd_bottom U slot L (c ++ [false])
      have bR := slotProd_bottom U slot R (c ++ [true])
      by_cases h1 : U (c ++ [false])
      · by_cases h2 : U (c ++ [true])
        · simp only [Good, h1, h2, ↓reduceIte] at hG
          obtain ⟨gL, gR, hd⟩ := hG
          have hP : ∀ τ, slotProd U slot (add α β L R) c τ =
              slotProd U slot L (c ++ [false]) τ * slotProd U slot R (c ++ [true]) τ := by
            intro τ
            simp only [slotProd, h1, h2, ↓reduceIte]
          obtain ⟨hb, hLm, hRm, -⟩ := branch_step hP bL bR hd
            (fun τ h => slotProd_of_not_used U slot L _ τ h)
            (fun τ h => slotProd_of_not_used U slot R _ τ h) (ihL gL).1 (ihR gR).1
          have hused : used U slot (add α β L R) c =
              used U slot L (c ++ [false]) ∪ used U slot R (c ++ [true]) := by
            simp only [used, h1, h2, ↓reduceIte]
          have hact : activeSlot U slot (add α β L R) c = none := by
            simp only [activeSlot, h1, h2, ↓reduceIte]
          refine ⟨?_, fun τ h => by rw [hact] at h; cases h⟩
          rw [hused]
          simp only [toPoly]
          exact Submodule.add_mem _ (C_mul_mem_Rep (Submodule.add_mem _ hLm hRm) α)
            (C_mem_Rep (unit11_of_bottom hb) _ β)
        · simp only [Good, h1, h2, ↓reduceIte] at hG
          obtain ⟨gL, hconst, hlink⟩ := hG
          have hP : ∀ τ, slotProd U slot (add α β L R) c τ =
              (if slot c = some τ then addMat α β R.toPoly else 1) *
                slotProd U slot L (c ++ [false]) τ := by
            intro τ
            simp only [slotProd, h1, h2, ↓reduceIte, gateIn]
          have hvec : addMat α β R.toPoly *ᵥ ![L.toPoly, 1] = ![(add α β L R).toPoly, 1] := by
            rw [addMat_mulVec]
            simp [toPoly]
          have hcst : slot c = none → (∃ a, addMat α β R.toPoly 0 0 = C a) ∧
              ∃ b, addMat α β R.toPoly 0 1 = C b := by
            intro hn
            obtain ⟨a, ha⟩ := hconst hn
            rw [ha]
            exact addMat_const α β a
          obtain ⟨-, hrep, hact⟩ := chain_step hP bL (addMat_bottom _ _ _) (ihL gL).1
            (act_of_link U slot (ihL gL).1 (ihL gL).2 hlink) hvec hcst
          have hused : used U slot (add α β L R) c =
              (slot c).toFinset ∪ used U slot L (c ++ [false]) := by
            simp only [used, h1, h2, ↓reduceIte]
          have hactG : activeSlot U slot (add α β L R) c = slot c := by
            simp only [activeSlot, h1, h2, ↓reduceIte]
          rw [hused, hactG]
          exact ⟨hrep, hact⟩
      · by_cases h2 : U (c ++ [true])
        · simp only [Good, h1, h2, ↓reduceIte] at hG
          obtain ⟨gR, hconst, hlink⟩ := hG
          have hP : ∀ τ, slotProd U slot (add α β L R) c τ =
              (if slot c = some τ then addMat α β L.toPoly else 1) *
                slotProd U slot R (c ++ [true]) τ := by
            intro τ
            simp only [slotProd, h1, h2, ↓reduceIte, gateIn]
          have hvec : addMat α β L.toPoly *ᵥ ![R.toPoly, 1] = ![(add α β L R).toPoly, 1] := by
            rw [addMat_mulVec]
            simp [toPoly, add_comm]
          have hcst : slot c = none → (∃ a, addMat α β L.toPoly 0 0 = C a) ∧
              ∃ b, addMat α β L.toPoly 0 1 = C b := by
            intro hn
            obtain ⟨a, ha⟩ := hconst hn
            rw [ha]
            exact addMat_const α β a
          obtain ⟨-, hrep, hact⟩ := chain_step hP bR (addMat_bottom _ _ _) (ihR gR).1
            (act_of_link U slot (ihR gR).1 (ihR gR).2 hlink) hvec hcst
          have hused : used U slot (add α β L R) c =
              (slot c).toFinset ∪ used U slot R (c ++ [true]) := by
            simp only [used, h1, h2, ↓reduceIte]
          have hactG : activeSlot U slot (add α β L R) c = slot c := by
            simp only [activeSlot, h1, h2, ↓reduceIte]
          rw [hused, hactG]
          exact ⟨hrep, hact⟩
        · simp only [Good, h1, h2, ↓reduceIte] at hG
          obtain ⟨a, ha⟩ := hG
          have hact : activeSlot U slot (add α β L R) c = none := by
            simp only [activeSlot, h1, h2, ↓reduceIte]
          refine ⟨?_, fun τ h => by rw [hact] at h; cases h⟩
          rw [ha]
          exact C_mem_Rep (unit11_of_bottom (slotProd_bottom U slot _ c)) _ a
  | mul α β L R, c, hG => by
      have ihL := rep L (c ++ [false])
      have ihR := rep R (c ++ [true])
      have bL := slotProd_bottom U slot L (c ++ [false])
      have bR := slotProd_bottom U slot R (c ++ [true])
      by_cases h1 : U (c ++ [false])
      · by_cases h2 : U (c ++ [true])
        · simp only [Good, h1, h2, ↓reduceIte] at hG
          obtain ⟨gL, gR, hd⟩ := hG
          have hP : ∀ τ, slotProd U slot (mul α β L R) c τ =
              slotProd U slot L (c ++ [false]) τ * slotProd U slot R (c ++ [true]) τ := by
            intro τ
            simp only [slotProd, h1, h2, ↓reduceIte]
          obtain ⟨hb, -, -, hLR⟩ := branch_step hP bL bR hd
            (fun τ h => slotProd_of_not_used U slot L _ τ h)
            (fun τ h => slotProd_of_not_used U slot R _ τ h) (ihL gL).1 (ihR gR).1
          have hused : used U slot (mul α β L R) c =
              used U slot L (c ++ [false]) ∪ used U slot R (c ++ [true]) := by
            simp only [used, h1, h2, ↓reduceIte]
          have hact : activeSlot U slot (mul α β L R) c = none := by
            simp only [activeSlot, h1, h2, ↓reduceIte]
          refine ⟨?_, fun τ h => by rw [hact] at h; cases h⟩
          rw [hused]
          simp only [toPoly]
          exact Submodule.add_mem _ (C_mul_mem_Rep hLR α) (C_mem_Rep (unit11_of_bottom hb) _ β)
        · simp only [Good, h1, h2, ↓reduceIte] at hG
          obtain ⟨gL, hconst, hlink⟩ := hG
          have hP : ∀ τ, slotProd U slot (mul α β L R) c τ =
              (if slot c = some τ then mulMat α β R.toPoly else 1) *
                slotProd U slot L (c ++ [false]) τ := by
            intro τ
            simp only [slotProd, h1, h2, ↓reduceIte, gateIn]
          have hvec : mulMat α β R.toPoly *ᵥ ![L.toPoly, 1] = ![(mul α β L R).toPoly, 1] := by
            rw [mulMat_mulVec]
            simp [toPoly]
          have hcst : slot c = none → (∃ a, mulMat α β R.toPoly 0 0 = C a) ∧
              ∃ b, mulMat α β R.toPoly 0 1 = C b := by
            intro hn
            obtain ⟨a, ha⟩ := hconst hn
            rw [ha]
            exact mulMat_const α β a
          obtain ⟨-, hrep, hact⟩ := chain_step hP bL (mulMat_bottom _ _ _) (ihL gL).1
            (act_of_link U slot (ihL gL).1 (ihL gL).2 hlink) hvec hcst
          have hused : used U slot (mul α β L R) c =
              (slot c).toFinset ∪ used U slot L (c ++ [false]) := by
            simp only [used, h1, h2, ↓reduceIte]
          have hactG : activeSlot U slot (mul α β L R) c = slot c := by
            simp only [activeSlot, h1, h2, ↓reduceIte]
          rw [hused, hactG]
          exact ⟨hrep, hact⟩
      · by_cases h2 : U (c ++ [true])
        · simp only [Good, h1, h2, ↓reduceIte] at hG
          obtain ⟨gR, hconst, hlink⟩ := hG
          have hP : ∀ τ, slotProd U slot (mul α β L R) c τ =
              (if slot c = some τ then mulMat α β L.toPoly else 1) *
                slotProd U slot R (c ++ [true]) τ := by
            intro τ
            simp only [slotProd, h1, h2, ↓reduceIte, gateIn]
          have hvec : mulMat α β L.toPoly *ᵥ ![R.toPoly, 1] = ![(mul α β L R).toPoly, 1] := by
            rw [mulMat_mulVec]
            simp [toPoly, mul_comm]
          have hcst : slot c = none → (∃ a, mulMat α β L.toPoly 0 0 = C a) ∧
              ∃ b, mulMat α β L.toPoly 0 1 = C b := by
            intro hn
            obtain ⟨a, ha⟩ := hconst hn
            rw [ha]
            exact mulMat_const α β a
          obtain ⟨-, hrep, hact⟩ := chain_step hP bR (mulMat_bottom _ _ _) (ihR gR).1
            (act_of_link U slot (ihR gR).1 (ihR gR).2 hlink) hvec hcst
          have hused : used U slot (mul α β L R) c =
              (slot c).toFinset ∪ used U slot R (c ++ [true]) := by
            simp only [used, h1, h2, ↓reduceIte]
          have hactG : activeSlot U slot (mul α β L R) c = slot c := by
            simp only [activeSlot, h1, h2, ↓reduceIte]
          rw [hused, hactG]
          exact ⟨hrep, hact⟩
        · simp only [Good, h1, h2, ↓reduceIte] at hG
          obtain ⟨a, ha⟩ := hG
          have hact : activeSlot U slot (mul α β L R) c = none := by
            simp only [activeSlot, h1, h2, ↓reduceIte]
          refine ⟨?_, fun τ h => by rw [hact] at h; cases h⟩
          rw [ha]
          exact C_mem_Rep (unit11_of_bottom (slotProd_bottom U slot _ c)) _ a
  | leaf i a b, c, hG => by
      obtain ⟨e, he⟩ := hG
      refine ⟨?_, fun τ h => by simp [activeSlot] at h⟩
      rw [he]
      exact C_mem_Rep (unit11_of_bottom (slotProd_bottom U slot _ c)) _ e
  | const d, c, _ => by
      refine ⟨?_, fun τ h => by simp [activeSlot] at h⟩
      exact C_mem_Rep (unit11_of_bottom (slotProd_bottom U slot _ c)) _ d

end FormulaRep

section Labels

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]
variable (U : List Bool → Prop) [DecidablePred U] (slot : List Bool → Option σ)
  (lab : List Bool → ℕ)

/-- Düğüm `c`'nin `(τ, y)` grubuna katkısı. -/
noncomputable def gateInLab (c : List Bool) (M : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K))
    (τ : σ) (y : ℕ) : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K) :=
  if slot c = some τ ∧ lab c = y then M else 1

/-- **Değişken grubu matrisleri.** `τ` yuvasında etiketi `y` olan düğümlerin zincir sırasıyla
çarpımı (madde 10.7: grup içindeki sabit düğümler aynı etiketi taşır). -/
noncomputable def labProd :
    Formula K → List Bool → σ → ℕ → Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)
  | add α β L R, c, τ, y =>
      if U (c ++ [false]) then
        if U (c ++ [true]) then labProd L (c ++ [false]) τ y * labProd R (c ++ [true]) τ y
        else gateInLab slot lab c (addMat α β R.toPoly) τ y * labProd L (c ++ [false]) τ y
      else if U (c ++ [true]) then
        gateInLab slot lab c (addMat α β L.toPoly) τ y * labProd R (c ++ [true]) τ y
      else 1
  | mul α β L R, c, τ, y =>
      if U (c ++ [false]) then
        if U (c ++ [true]) then labProd L (c ++ [false]) τ y * labProd R (c ++ [true]) τ y
        else gateInLab slot lab c (mulMat α β R.toPoly) τ y * labProd L (c ++ [false]) τ y
      else if U (c ++ [true]) then
        gateInLab slot lab c (mulMat α β L.toPoly) τ y * labProd R (c ++ [true]) τ y
      else 1
  | _, _, _, _ => 1

/-- `τ` yuvasında alt ağaçta görülen etiketler. -/
def labs : Formula K → List Bool → σ → Finset ℕ
  | add _ _ L R, c, τ =>
      if U (c ++ [false]) then
        if U (c ++ [true]) then labs L (c ++ [false]) τ ∪ labs R (c ++ [true]) τ
        else (if slot c = some τ then {lab c} else ∅) ∪ labs L (c ++ [false]) τ
      else if U (c ++ [true]) then (if slot c = some τ then {lab c} else ∅) ∪ labs R (c ++ [true]) τ
      else ∅
  | mul _ _ L R, c, τ =>
      if U (c ++ [false]) then
        if U (c ++ [true]) then labs L (c ++ [false]) τ ∪ labs R (c ++ [true]) τ
        else (if slot c = some τ then {lab c} else ∅) ∪ labs L (c ++ [false]) τ
      else if U (c ++ [true]) then (if slot c = some τ then {lab c} else ∅) ∪ labs R (c ++ [true]) τ
      else ∅
  | _, _, _ => ∅

/-- **Etiket monotonluğu** (AC.1 blok lemmasından gelecek): zincir düğümünün yuvası `τ` ise
altındaki aynı yuvalı etiketler ya kendi etiketidir ya da `r τ` sırasında sonra gelir. -/
def LabGood (r : σ → ℕ → ℕ → Prop) : Formula K → List Bool → Prop
  | add _ _ L R, c =>
      if U (c ++ [false]) then
        if U (c ++ [true]) then LabGood r L (c ++ [false]) ∧ LabGood r R (c ++ [true])
        else LabGood r L (c ++ [false]) ∧ ∀ τ, slot c = some τ →
          ∀ y ∈ labs U slot lab L (c ++ [false]) τ, y = lab c ∨ r τ (lab c) y
      else if U (c ++ [true]) then
        LabGood r R (c ++ [true]) ∧ ∀ τ, slot c = some τ →
          ∀ y ∈ labs U slot lab R (c ++ [true]) τ, y = lab c ∨ r τ (lab c) y
      else True
  | mul _ _ L R, c =>
      if U (c ++ [false]) then
        if U (c ++ [true]) then LabGood r L (c ++ [false]) ∧ LabGood r R (c ++ [true])
        else LabGood r L (c ++ [false]) ∧ ∀ τ, slot c = some τ →
          ∀ y ∈ labs U slot lab L (c ++ [false]) τ, y = lab c ∨ r τ (lab c) y
      else if U (c ++ [true]) then
        LabGood r R (c ++ [true]) ∧ ∀ τ, slot c = some τ →
          ∀ y ∈ labs U slot lab R (c ++ [true]) τ, y = lab c ∨ r τ (lab c) y
      else True
  | _, _ => True

omit [Fintype σ] in
theorem labProd_of_not_labs : ∀ (G : Formula K) (c : List Bool) (τ : σ) (y : ℕ),
    y ∉ labs U slot lab G c τ → labProd U slot lab G c τ y = 1
  | add α β L R, c, τ, y, h => by
      have gl : ∀ M : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K),
          y ∉ (if slot c = some τ then ({lab c} : Finset ℕ) else ∅) →
          gateInLab slot lab c M τ y = 1 := by
        intro M hy
        rw [gateInLab, ite_eq_right_iff]
        rintro ⟨e1, e2⟩
        exact absurd (by simp [e1, e2]) hy
      by_cases h1 : U (c ++ [false]) <;> by_cases h2 : U (c ++ [true]) <;>
        simp only [labs, labProd, h1, h2, ↓reduceIte, Finset.mem_union, not_or] at h ⊢
      · rw [labProd_of_not_labs L _ τ y h.1, labProd_of_not_labs R _ τ y h.2, Matrix.one_mul]
      · rw [gl _ h.1, labProd_of_not_labs L _ τ y h.2, Matrix.one_mul]
      · rw [gl _ h.1, labProd_of_not_labs R _ τ y h.2, Matrix.one_mul]
  | mul α β L R, c, τ, y, h => by
      have gl : ∀ M : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K),
          y ∉ (if slot c = some τ then ({lab c} : Finset ℕ) else ∅) →
          gateInLab slot lab c M τ y = 1 := by
        intro M hy
        rw [gateInLab, ite_eq_right_iff]
        rintro ⟨e1, e2⟩
        exact absurd (by simp [e1, e2]) hy
      by_cases h1 : U (c ++ [false]) <;> by_cases h2 : U (c ++ [true]) <;>
        simp only [labs, labProd, h1, h2, ↓reduceIte, Finset.mem_union, not_or] at h ⊢
      · rw [labProd_of_not_labs L _ τ y h.1, labProd_of_not_labs R _ τ y h.2, Matrix.one_mul]
      · rw [gl _ h.1, labProd_of_not_labs L _ τ y h.2, Matrix.one_mul]
      · rw [gl _ h.1, labProd_of_not_labs R _ τ y h.2, Matrix.one_mul]
  | leaf _ _ _, _, _, _, _ => rfl
  | const _, _, _, _, _ => rfl

omit [Field K] [Fintype σ] in
theorem labs_subset_used_aux : ∀ (G : Formula K) (c : List Bool) (τ : σ),
    τ ∉ used U slot G c → labs U slot lab G c τ = ∅
  | add α β L R, c, τ, h => by
      have gs : τ ∉ (slot c).toFinset →
          (if slot c = some τ then ({lab c} : Finset ℕ) else ∅) = ∅ := by
        intro hn
        rw [ite_eq_right_iff]
        intro e
        exact absurd (by simp [e]) hn
      by_cases h1 : U (c ++ [false]) <;> by_cases h2 : U (c ++ [true]) <;>
        simp only [used, labs, h1, h2, ↓reduceIte, Finset.mem_union, not_or] at h ⊢
      · rw [labs_subset_used_aux L _ τ h.1, labs_subset_used_aux R _ τ h.2, Finset.empty_union]
      · rw [gs h.1, labs_subset_used_aux L _ τ h.2, Finset.empty_union]
      · rw [gs h.1, labs_subset_used_aux R _ τ h.2, Finset.empty_union]
  | mul α β L R, c, τ, h => by
      have gs : τ ∉ (slot c).toFinset →
          (if slot c = some τ then ({lab c} : Finset ℕ) else ∅) = ∅ := by
        intro hn
        rw [ite_eq_right_iff]
        intro e
        exact absurd (by simp [e]) hn
      by_cases h1 : U (c ++ [false]) <;> by_cases h2 : U (c ++ [true]) <;>
        simp only [used, labs, h1, h2, ↓reduceIte, Finset.mem_union, not_or] at h ⊢
      · rw [labs_subset_used_aux L _ τ h.1, labs_subset_used_aux R _ τ h.2, Finset.empty_union]
      · rw [gs h.1, labs_subset_used_aux L _ τ h.2, Finset.empty_union]
      · rw [gs h.1, labs_subset_used_aux R _ τ h.2, Finset.empty_union]
  | leaf _ _ _, _, _, _ => rfl
  | const _, _, _, _ => rfl

/-- Liste çarpımında tek bir grubun soldan çarpılması. -/
theorem list_prod_gate {M : Type*} [Monoid M] (ys : List ℕ) (x : ℕ) (A : M) (f g : ℕ → M)
    (hys : ys.Nodup) (hx : x ∈ ys) (hpre : ∀ pre post, ys = pre ++ x :: post → ∀ y ∈ pre, f y = 1)
    (hg : ∀ y, g y = (if x = y then A else 1) * f y) :
    (ys.map g).prod = A * (ys.map f).prod := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
  have hpf := hpre pre post rfl
  rw [List.nodup_append] at hys
  have hxpre : x ∉ pre := fun h => hys.2.2 x h x (List.mem_cons_self) rfl
  have hxpost : x ∉ post := (List.nodup_cons.mp hys.2.1).1
  have hgpre : pre.map g = pre.map f := List.map_congr_left (fun y hy => by
    have hne : ¬ x = y := fun (e : x = y) => hxpre (e ▸ hy)
    simp only [hg y, hne, ↓reduceIte, one_mul])
  have hgpost : post.map g = post.map f := List.map_congr_left (fun y hy => by
    have hne : ¬ x = y := fun (e : x = y) => hxpost (e ▸ hy)
    simp only [hg y, hne, ↓reduceIte, one_mul])
  have h1 : (pre.map f).prod = 1 := List.prod_eq_one (fun z hz => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact hpf y hy)
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, hgpre, hgpost,
    h1, one_mul, hg x, ite_true, mul_assoc]

end Labels

section Grouping

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]
variable (U : List Bool → Prop) [DecidablePred U] (slot : List Bool → Option σ)
  (lab : List Bool → ℕ)

omit [Fintype σ] in
theorem gateInLab_some {c : List Bool} {τ : σ} (hs : slot c = some τ)
    (M : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)) (y : ℕ) :
    gateInLab slot lab c M τ y = if lab c = y then M else 1 := by
  simp [gateInLab, hs]

omit [Fintype σ] in
theorem gateInLab_not {c : List Bool} {τ : σ} (hs : ¬ slot c = some τ)
    (M : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)) (y : ℕ) :
    gateInLab slot lab c M τ y = 1 := by
  simp [gateInLab, hs]

omit [Fintype σ] in
/-- Zincir düğümü adımı (gruplama). -/
theorem group_step (r : σ → ℕ → ℕ → Prop) (hirr : ∀ τ a, ¬ r τ a a)
    (hasym : ∀ τ a b, r τ a b → ¬ r τ b a) {c : List Bool} {τ : σ} (ys : List ℕ)
    (hnd : ys.Nodup) (hsort : ys.Pairwise (r τ))
    (M : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K))
    (Pc : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)) (f : ℕ → Matrix (Fin 2) (Fin 2) _)
    (labsc : Finset ℕ) (hf1 : ∀ y, y ∉ labsc → f y = 1)
    (hmono : slot c = some τ → ∀ y ∈ labsc, y = lab c ∨ r τ (lab c) y)
    (hmem : slot c = some τ → lab c ∈ ys)
    (hIH : Pc = (ys.map f).prod) :
    gateIn slot c M τ * Pc = (ys.map fun y => gateInLab slot lab c M τ y * f y).prod := by
  by_cases hs : slot c = some τ
  · have hg : gateIn slot c M τ = M := by simp [gateIn, hs]
    rw [hg, hIH]
    symm
    apply list_prod_gate ys (lab c) M f _ hnd (hmem hs)
    · intro pre post hsplit y hy
      apply hf1
      intro hyl
      have hr : r τ y (lab c) := by
        rw [hsplit, List.pairwise_append] at hsort
        exact hsort.2.2 y hy (lab c) List.mem_cons_self
      rcases hmono hs y hyl with e | e
      · rw [e] at hr
        exact hirr τ _ hr
      · exact hasym τ _ _ e hr
    · intro y
      rw [gateInLab_some slot lab hs]
  · have hg : gateIn slot c M τ = 1 := by simp [gateIn, hs]
    rw [hg, Matrix.one_mul, hIH]
    congr 1
    apply List.map_congr_left
    intro y _
    rw [gateInLab_not slot lab hs, Matrix.one_mul]

omit [Fintype σ] in
/-- **Gruplama teoremi.** Etiketler monoton ve her yuvanın etiketleri `ys τ` listesinde (`r τ`
sırasıyla, tekrarsız) ise her yuva matrisi, değişken grubu matrislerinin `ys τ` sırasıyla
çarpımıdır (geri yuvada `ys τ` ters sıradır, madde 10.8). -/
theorem slotProd_eq_prod (r : σ → ℕ → ℕ → Prop) (hirr : ∀ τ a, ¬ r τ a a)
    (hasym : ∀ τ a b, r τ a b → ¬ r τ b a) (ys : σ → List ℕ) (hnd : ∀ τ, (ys τ).Nodup)
    (hsort : ∀ τ, (ys τ).Pairwise (r τ)) :
    ∀ (G : Formula K) (c : List Bool), Good U slot G c → LabGood U slot lab r G c →
      (∀ τ, labs U slot lab G c τ ⊆ (ys τ).toFinset) →
      ∀ τ, slotProd U slot G c τ = ((ys τ).map (labProd U slot lab G c τ)).prod
  | add α β L R, c, hG, hL, hlabs, τ => by
      by_cases h1 : U (c ++ [false])
      · by_cases h2 : U (c ++ [true])
        · simp only [Good, h1, h2, ↓reduceIte] at hG
          simp only [LabGood, h1, h2, ↓reduceIte] at hL
          have hlL : ∀ τ, labs U slot lab L (c ++ [false]) τ ⊆ (ys τ).toFinset := fun τ x hx =>
            hlabs τ (by simp only [labs, h1, h2, ↓reduceIte]; exact Finset.mem_union_left _ hx)
          have hlR : ∀ τ, labs U slot lab R (c ++ [true]) τ ⊆ (ys τ).toFinset := fun τ x hx =>
            hlabs τ (by simp only [labs, h1, h2, ↓reduceIte]; exact Finset.mem_union_right _ hx)
          have iL := slotProd_eq_prod r hirr hasym ys hnd hsort L _ hG.1 hL.1 hlL τ
          have iR := slotProd_eq_prod r hirr hasym ys hnd hsort R _ hG.2.1 hL.2 hlR τ
          simp only [slotProd, labProd, h1, h2, ↓reduceIte]
          by_cases hR : τ ∈ used U slot R (c ++ [true])
          · have hnL : τ ∉ used U slot L (c ++ [false]) :=
              fun h => Finset.disjoint_left.mp hG.2.2 h hR
            rw [slotProd_of_not_used U slot L _ τ hnL, Matrix.one_mul, iR]
            congr 1
            apply List.map_congr_left
            intro y _
            rw [labProd_of_not_labs U slot lab L _ τ y (by
              rw [labs_subset_used_aux U slot lab L _ τ hnL]; simp), Matrix.one_mul]
          · rw [slotProd_of_not_used U slot R _ τ hR, Matrix.mul_one, iL]
            congr 1
            apply List.map_congr_left
            intro y _
            rw [labProd_of_not_labs U slot lab R _ τ y (by
              rw [labs_subset_used_aux U slot lab R _ τ hR]; simp), Matrix.mul_one]
        · simp only [Good, h1, h2, ↓reduceIte] at hG
          simp only [LabGood, h1, h2, ↓reduceIte] at hL
          have hlL : ∀ τ, labs U slot lab L (c ++ [false]) τ ⊆ (ys τ).toFinset := fun τ x hx =>
            hlabs τ (by simp only [labs, h1, h2, ↓reduceIte]; exact Finset.mem_union_right _ hx)
          have iL := slotProd_eq_prod r hirr hasym ys hnd hsort L _ hG.1 hL.1 hlL τ
          simp only [slotProd, labProd, h1, h2, ↓reduceIte]
          exact group_step slot lab r hirr hasym (ys τ) (hnd τ) (hsort τ) _ _ _ _
            (labProd_of_not_labs U slot lab L _ τ) (hL.2 τ)
            (fun hs => List.mem_toFinset.mp (hlabs τ (by
              simp only [labs, h1, h2, hs, ↓reduceIte]; simp))) iL
      · by_cases h2 : U (c ++ [true])
        · simp only [Good, h1, h2, ↓reduceIte] at hG
          simp only [LabGood, h1, h2, ↓reduceIte] at hL
          have hlR : ∀ τ, labs U slot lab R (c ++ [true]) τ ⊆ (ys τ).toFinset := fun τ x hx =>
            hlabs τ (by simp only [labs, h1, h2, ↓reduceIte]; exact Finset.mem_union_right _ hx)
          have iR := slotProd_eq_prod r hirr hasym ys hnd hsort R _ hG.1 hL.1 hlR τ
          simp only [slotProd, labProd, h1, h2, ↓reduceIte]
          exact group_step slot lab r hirr hasym (ys τ) (hnd τ) (hsort τ) _ _ _ _
            (labProd_of_not_labs U slot lab R _ τ) (hL.2 τ)
            (fun hs => List.mem_toFinset.mp (hlabs τ (by
              simp only [labs, h1, h2, hs, ↓reduceIte]; simp))) iR
        · simp only [slotProd, labProd, h1, h2, ↓reduceIte]
          simp
  | mul α β L R, c, hG, hL, hlabs, τ => by
      by_cases h1 : U (c ++ [false])
      · by_cases h2 : U (c ++ [true])
        · simp only [Good, h1, h2, ↓reduceIte] at hG
          simp only [LabGood, h1, h2, ↓reduceIte] at hL
          have hlL : ∀ τ, labs U slot lab L (c ++ [false]) τ ⊆ (ys τ).toFinset := fun τ x hx =>
            hlabs τ (by simp only [labs, h1, h2, ↓reduceIte]; exact Finset.mem_union_left _ hx)
          have hlR : ∀ τ, labs U slot lab R (c ++ [true]) τ ⊆ (ys τ).toFinset := fun τ x hx =>
            hlabs τ (by simp only [labs, h1, h2, ↓reduceIte]; exact Finset.mem_union_right _ hx)
          have iL := slotProd_eq_prod r hirr hasym ys hnd hsort L _ hG.1 hL.1 hlL τ
          have iR := slotProd_eq_prod r hirr hasym ys hnd hsort R _ hG.2.1 hL.2 hlR τ
          simp only [slotProd, labProd, h1, h2, ↓reduceIte]
          by_cases hR : τ ∈ used U slot R (c ++ [true])
          · have hnL : τ ∉ used U slot L (c ++ [false]) :=
              fun h => Finset.disjoint_left.mp hG.2.2 h hR
            rw [slotProd_of_not_used U slot L _ τ hnL, Matrix.one_mul, iR]
            congr 1
            apply List.map_congr_left
            intro y _
            rw [labProd_of_not_labs U slot lab L _ τ y (by
              rw [labs_subset_used_aux U slot lab L _ τ hnL]; simp), Matrix.one_mul]
          · rw [slotProd_of_not_used U slot R _ τ hR, Matrix.mul_one, iL]
            congr 1
            apply List.map_congr_left
            intro y _
            rw [labProd_of_not_labs U slot lab R _ τ y (by
              rw [labs_subset_used_aux U slot lab R _ τ hR]; simp), Matrix.mul_one]
        · simp only [Good, h1, h2, ↓reduceIte] at hG
          simp only [LabGood, h1, h2, ↓reduceIte] at hL
          have hlL : ∀ τ, labs U slot lab L (c ++ [false]) τ ⊆ (ys τ).toFinset := fun τ x hx =>
            hlabs τ (by simp only [labs, h1, h2, ↓reduceIte]; exact Finset.mem_union_right _ hx)
          have iL := slotProd_eq_prod r hirr hasym ys hnd hsort L _ hG.1 hL.1 hlL τ
          simp only [slotProd, labProd, h1, h2, ↓reduceIte]
          exact group_step slot lab r hirr hasym (ys τ) (hnd τ) (hsort τ) _ _ _ _
            (labProd_of_not_labs U slot lab L _ τ) (hL.2 τ)
            (fun hs => List.mem_toFinset.mp (hlabs τ (by
              simp only [labs, h1, h2, hs, ↓reduceIte]; simp))) iL
      · by_cases h2 : U (c ++ [true])
        · simp only [Good, h1, h2, ↓reduceIte] at hG
          simp only [LabGood, h1, h2, ↓reduceIte] at hL
          have hlR : ∀ τ, labs U slot lab R (c ++ [true]) τ ⊆ (ys τ).toFinset := fun τ x hx =>
            hlabs τ (by simp only [labs, h1, h2, ↓reduceIte]; exact Finset.mem_union_right _ hx)
          have iR := slotProd_eq_prod r hirr hasym ys hnd hsort R _ hG.1 hL.1 hlR τ
          simp only [slotProd, labProd, h1, h2, ↓reduceIte]
          exact group_step slot lab r hirr hasym (ys τ) (hnd τ) (hsort τ) _ _ _ _
            (labProd_of_not_labs U slot lab R _ τ) (hL.2 τ)
            (fun hs => List.mem_toFinset.mp (hlabs τ (by
              simp only [labs, h1, h2, hs, ↓reduceIte]; simp))) iR
        · simp only [slotProd, labProd, h1, h2, ↓reduceIte]
          simp
  | leaf _ _ _, _, _, _, _, _ => by simp [slotProd, labProd]
  | const _, _, _, _, _, _ => by simp [slotProd, labProd]

end Grouping

section VarsUnits

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]
variable (U : List Bool → Prop) [DecidablePred U] (slot : List Bool → Option σ)
  (lab : List Bool → ℕ)

/-- Yuvaya giren düğümün yan alt ağacı yalnız düğümün etiketine bağlıdır (madde 8 + 9). -/
def SideVars : Formula K → List Bool → Prop
  | add _ _ L R, c =>
      if U (c ++ [false]) then
        if U (c ++ [true]) then SideVars L (c ++ [false]) ∧ SideVars R (c ++ [true])
        else SideVars L (c ++ [false]) ∧
          ∀ τ, slot c = some τ → R.toPoly ∈ supported K ({lab c} : Set ℕ)
      else if U (c ++ [true]) then
        SideVars R (c ++ [true]) ∧ ∀ τ, slot c = some τ → L.toPoly ∈ supported K ({lab c} : Set ℕ)
      else True
  | mul _ _ L R, c =>
      if U (c ++ [false]) then
        if U (c ++ [true]) then SideVars L (c ++ [false]) ∧ SideVars R (c ++ [true])
        else SideVars L (c ++ [false]) ∧
          ∀ τ, slot c = some τ → R.toPoly ∈ supported K ({lab c} : Set ℕ)
      else if U (c ++ [true]) then
        SideVars R (c ++ [true]) ∧ ∀ τ, slot c = some τ → L.toPoly ∈ supported K ({lab c} : Set ℕ)
      else True
  | _, _ => True

theorem C_mem_supported (a : K) (S : Set ℕ) : (C a : MvPolynomial ℕ K) ∈ supported K S := by
  rw [mem_supported, vars_C]
  simp

/-- Girdileri `supported K S` içinde olan matrisler. -/
def MatIn (S : Set ℕ) (M : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)) : Prop :=
  ∀ i j, M i j ∈ supported K S

theorem MatIn.mul {S : Set ℕ} {A B : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)}
    (hA : MatIn S A) (hB : MatIn S B) : MatIn S (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact Subalgebra.sum_mem _ (fun k _ => Subalgebra.mul_mem _ (hA i k) (hB k j))

theorem MatIn.one (S : Set ℕ) : MatIn S (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)) :=
  fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _

theorem MatIn.of_addMat {S : Set ℕ} (α β : K) {s : MvPolynomial ℕ K} (hs : s ∈ supported K S) :
    MatIn S (addMat α β s) := fun i j => by
  fin_cases i <;> fin_cases j
  · simpa [addMat] using C_mem_supported α S
  · simpa [addMat] using Subalgebra.add_mem _ (Subalgebra.mul_mem _ (C_mem_supported α S) hs)
      (C_mem_supported β S)
  · simp [addMat]
  · simp [addMat]

theorem MatIn.of_mulMat {S : Set ℕ} (α β : K) {s : MvPolynomial ℕ K} (hs : s ∈ supported K S) :
    MatIn S (mulMat α β s) := fun i j => by
  fin_cases i <;> fin_cases j
  · simpa [mulMat] using Subalgebra.mul_mem _ (C_mem_supported α S) hs
  · simpa [mulMat] using C_mem_supported β S
  · simp [mulMat]
  · simp [mulMat]

omit [Fintype σ] in
theorem gateInLab_in {c : List Bool} {τ : σ} {y : ℕ}
    {M : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)}
    (hM : slot c = some τ → MatIn ({lab c} : Set ℕ) M) :
    MatIn ({y} : Set ℕ) (gateInLab slot lab c M τ y) := by
  unfold gateInLab
  split_ifs with h
  · rw [← h.2]
    exact hM h.1
  · exact MatIn.one _

omit [Fintype σ] in
/-- **Grup matrisleri tek değişkenlidir.** -/
theorem labProd_in : ∀ (G : Formula K) (c : List Bool), SideVars U slot lab G c →
    ∀ τ y, MatIn ({y} : Set ℕ) (labProd U slot lab G c τ y)
  | add α β L R, c, h, τ, y => by
      by_cases h1 : U (c ++ [false]) <;> by_cases h2 : U (c ++ [true]) <;>
        simp only [SideVars, labProd, h1, h2, ↓reduceIte] at h ⊢
      · exact (labProd_in L _ h.1 τ y).mul (labProd_in R _ h.2 τ y)
      · exact (gateInLab_in slot lab (fun hs => MatIn.of_addMat α β (h.2 τ hs))).mul
          (labProd_in L _ h.1 τ y)
      · exact (gateInLab_in slot lab (fun hs => MatIn.of_addMat α β (h.2 τ hs))).mul
          (labProd_in R _ h.1 τ y)
      · exact MatIn.one _
  | mul α β L R, c, h, τ, y => by
      by_cases h1 : U (c ++ [false]) <;> by_cases h2 : U (c ++ [true]) <;>
        simp only [SideVars, labProd, h1, h2, ↓reduceIte] at h ⊢
      · exact (labProd_in L _ h.1 τ y).mul (labProd_in R _ h.2 τ y)
      · exact (gateInLab_in slot lab (fun hs => MatIn.of_mulMat α β (h.2 τ hs))).mul
          (labProd_in L _ h.1 τ y)
      · exact (gateInLab_in slot lab (fun hs => MatIn.of_mulMat α β (h.2 τ hs))).mul
          (labProd_in R _ h.1 τ y)
      · exact MatIn.one _
  | leaf _ _ _, _, _, _, _ => by simpa [labProd] using MatIn.one _
  | const _, _, _, _, _ => by simpa [labProd] using MatIn.one _

/-- Kapı katsayıları ve çocukların 0'daki değerleri sıfırdan farklı. -/
def GateUnits : Formula K → Prop
  | add α _ L R => α ≠ 0 ∧ constantCoeff L.toPoly ≠ 0 ∧ constantCoeff R.toPoly ≠ 0 ∧
      GateUnits L ∧ GateUnits R
  | mul α _ L R => α ≠ 0 ∧ constantCoeff L.toPoly ≠ 0 ∧ constantCoeff R.toPoly ≠ 0 ∧
      GateUnits L ∧ GateUnits R
  | _ => True

/-- **NX hipotezi ve `α ≠ 0`'dan kapı tersinirliği** (madde 10.11). -/
theorem gateUnits_of : ∀ (F : Formula K), F.NonzeroAtZero → F.WellFormed → GateUnits F
  | add α β L R, hH, hW => by
      obtain ⟨hα, hWL, hWR⟩ := hW
      refine ⟨hα, hH L ?_, hH R ?_, gateUnits_of L hH.left_add hWL,
        gateUnits_of R hH.right_add hWR⟩
      · simp only [properSubs, List.mem_append]
        exact Or.inl (mem_subs_self L)
      · simp only [properSubs, List.mem_append]
        exact Or.inr (mem_subs_self R)
  | mul α β L R, hH, hW => by
      obtain ⟨hα, hWL, hWR⟩ := hW
      refine ⟨hα, hH L ?_, hH R ?_, gateUnits_of L hH.left_mul hWL,
        gateUnits_of R hH.right_mul hWR⟩
      · simp only [properSubs, List.mem_append]
        exact Or.inl (mem_subs_self L)
      · simp only [properSubs, List.mem_append]
        exact Or.inr (mem_subs_self R)
  | leaf _ _ _, _, _ => trivial
  | const _, _, _ => trivial

theorem isUnit_map_mul {A B : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)}
    (hA : IsUnit (A.map constantCoeff)) (hB : IsUnit (B.map constantCoeff)) :
    IsUnit ((A * B).map constantCoeff) := by
  rw [Matrix.map_mul]
  exact hA.mul hB

theorem isUnit_addMat0 {α β : K} (hα : α ≠ 0) (s : MvPolynomial ℕ K) :
    IsUnit ((addMat α β s).map constantCoeff) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, isUnit_iff_ne_zero]
  simpa [addMat] using hα

theorem isUnit_mulMat0 {α β : K} (hα : α ≠ 0) {s : MvPolynomial ℕ K}
    (hs : constantCoeff s ≠ 0) : IsUnit ((mulMat α β s).map constantCoeff) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, isUnit_iff_ne_zero]
  simpa [mulMat] using mul_ne_zero hα hs

omit [Fintype σ] in
theorem isUnit_gateInLab {c : List Bool} {τ : σ} {y : ℕ}
    {M : Matrix (Fin 2) (Fin 2) (MvPolynomial ℕ K)} (hM : IsUnit (M.map constantCoeff)) :
    IsUnit ((gateInLab slot lab c M τ y).map constantCoeff) := by
  unfold gateInLab
  split_ifs
  · exact hM
  · simp

omit [Fintype σ] in
/-- **Grup matrisleri 0'da terslenebilirdir.** -/
theorem labProd_unit : ∀ (G : Formula K) (c : List Bool), GateUnits G →
    ∀ τ y, IsUnit ((labProd U slot lab G c τ y).map constantCoeff)
  | add α β L R, c, h, τ, y => by
      obtain ⟨hα, hL0, hR0, hL, hR⟩ := h
      by_cases h1 : U (c ++ [false]) <;> by_cases h2 : U (c ++ [true]) <;>
        simp only [labProd, h1, h2, ↓reduceIte]
      · exact isUnit_map_mul (labProd_unit L _ hL τ y) (labProd_unit R _ hR τ y)
      · exact isUnit_map_mul (isUnit_gateInLab slot lab (isUnit_addMat0 hα _))
          (labProd_unit L _ hL τ y)
      · exact isUnit_map_mul (isUnit_gateInLab slot lab (isUnit_addMat0 hα _))
          (labProd_unit R _ hR τ y)
      · simp
  | mul α β L R, c, h, τ, y => by
      obtain ⟨hα, hL0, hR0, hL, hR⟩ := h
      by_cases h1 : U (c ++ [false]) <;> by_cases h2 : U (c ++ [true]) <;>
        simp only [labProd, h1, h2, ↓reduceIte]
      · exact isUnit_map_mul (labProd_unit L _ hL τ y) (labProd_unit R _ hR τ y)
      · exact isUnit_map_mul (isUnit_gateInLab slot lab (isUnit_mulMat0 hα hR0))
          (labProd_unit L _ hL τ y)
      · exact isUnit_map_mul (isUnit_gateInLab slot lab (isUnit_mulMat0 hα hL0))
          (labProd_unit R _ hR τ y)
      · simp
  | leaf _ _ _, _, _, _, _ => by simp [labProd]
  | const _, _, _, _, _ => by simp [labProd]

end VarsUnits

end Formula

end NexusPit
