import NexusPit.Formula
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.CharP.Algebra

/-!
NEXUS-PIT — NX-086 madde 9: genel kısıtlamada polinom özelliklerinin korunması.

NX-083 AC (madde 9): seçilmeyen değişkenler `K = 𝔽(Y)` sabitleri olur; `p ≢ 0`, seçilenlerin
çarpımına bölünme ve kök dışındaki her düğümde `p_v(0, Y) ≠ 0` korunur.

* `restrict S φ c`: `S` sağlayan değişkenler değişken kalır, katsayılar `φ` ile taşınır;
  öteki `x_j`'ler `c j` sabitine döner (`a·x_j + b ↦ φ a · c j + φ b`).
* `toPoly_restrict`: kısıtlamanın polinomu `restrictHom` yerine koymasıdır.
* `reads_restrict`, `ReadK.restrict`: seçilenlerin okuma sayısı değişmez, ötekiler 0 olur.
* `restrictSym S`: simgesel kısıtlama, `x_j ↦ y_j ∈ 𝔽(y) = FractionRing (MvPolynomial ℕ K)`.
* `restrictSymHom_injective`: bu yerine koyma birebirdir (sol ters ile).
* `toPoly_restrictSym_eq_zero_iff`: kısıtlanmış polinom sıfır ⇔ özgün polinom sıfır.
* `prod_X_dvd_restrictSym`: seçilenlerin çarpımına bölünme korunur.
* `NonzeroAtZero.restrictSym`: NX hipotezi korunur.

Karakteristik 0 kullanılmadı: hepsi her cisim üzerinde geçerli. `𝔽` karakteristik 0 ise
`𝔽(y)` de karakteristik 0'dır (`CharZero (SymField K)` örneği).
-/

namespace NexusPit

namespace Formula

open MvPolynomial

section Restrict

variable {K M : Type*} [Field K] [Field M]

/-- **Genel kısıtlama.** `S` sağlayan değişkenler değişken kalır, katsayılar `φ` ile taşınır;
öteki `x_j`'ler `c j` sabitine döner. -/
def restrict (S : ℕ → Prop) [DecidablePred S] (φ : K →+* M) (c : ℕ → M) :
    Formula K → Formula M
  | leaf j a b => if S j then leaf j (φ a) (φ b) else const (φ a * c j + φ b)
  | const d => const (φ d)
  | add α β L R => add (φ α) (φ β) (L.restrict S φ c) (R.restrict S φ c)
  | mul α β L R => mul (φ α) (φ β) (L.restrict S φ c) (R.restrict S φ c)

variable (S : ℕ → Prop) [DecidablePred S] (φ : K →+* M) (c : ℕ → M)

/-- Seçilenlerin okuma sayısı değişmez, ötekilerinki 0 olur. -/
theorem reads_restrict (i : ℕ) :
    ∀ F : Formula K, (F.restrict S φ c).reads i = if S i then F.reads i else 0
  | leaf j a b => by
      unfold restrict
      by_cases hj : S j
      · by_cases hji : j = i
        · subst hji
          simp [hj, reads]
        · simp [hj, hji, reads]
      · by_cases hji : j = i
        · subst hji
          simp [hj, reads]
        · simp [hj, hji, reads]
  | const d => by simp [restrict, reads]
  | add α β L R => by
      simp only [restrict, reads, reads_restrict i L, reads_restrict i R]
      by_cases h : S i <;> simp [h]
  | mul α β L R => by
      simp only [restrict, reads, reads_restrict i L, reads_restrict i R]
      by_cases h : S i <;> simp [h]

/-- Kısıtlama read-k özelliğini korur. -/
theorem ReadK.restrict {k : ℕ} {F : Formula K} (h : F.ReadK k) :
    (F.restrict S φ c).ReadK k := by
  intro i
  rw [reads_restrict]
  split_ifs
  · exact h i
  · exact Nat.zero_le k

theorem subs_restrict :
    ∀ F : Formula K, (F.restrict S φ c).subs = F.subs.map (restrict S φ c)
  | leaf j a b => by
      simp only [subs, List.map_cons, List.map_nil]
      unfold restrict
      split_ifs <;> rfl
  | const d => rfl
  | add α β L R => by
      simp [restrict, subs, subs_restrict L, subs_restrict R]
  | mul α β L R => by
      simp [restrict, subs, subs_restrict L, subs_restrict R]

theorem properSubs_restrict :
    ∀ F : Formula K, (F.restrict S φ c).properSubs = F.properSubs.map (restrict S φ c)
  | leaf j a b => by
      unfold restrict
      split_ifs <;> rfl
  | const d => rfl
  | add α β L R => by simp [restrict, properSubs, subs_restrict]
  | mul α β L R => by simp [restrict, properSubs, subs_restrict]

/-- Kısıtlamanın polinomdaki karşılığı: `x_j ↦ x_j` (`S j`), `x_j ↦ c j` (değilse),
katsayılar `φ` ile. -/
noncomputable def restrictHom : MvPolynomial ℕ K →+* MvPolynomial ℕ M :=
  eval₂Hom (C.comp φ) (fun j => if S j then X j else C (c j))

/-- **Kısıtlanmış formülün polinomu, polinomun kısıtlamasıdır.** -/
theorem toPoly_restrict :
    ∀ F : Formula K, (F.restrict S φ c).toPoly = restrictHom S φ c F.toPoly
  | leaf j a b => by
      unfold restrict
      by_cases hj : S j <;> simp [hj, toPoly, restrictHom]
  | const d => by simp [restrict, toPoly, restrictHom]
  | add α β L R => by
      simp only [restrict, toPoly, toPoly_restrict L, toPoly_restrict R, map_add, map_mul]
      simp [restrictHom]
  | mul α β L R => by
      simp only [restrict, toPoly, toPoly_restrict L, toPoly_restrict R, map_add, map_mul]
      simp [restrictHom]

end Restrict

section Symbolic

variable {K : Type*} [Field K]

/-- Simgesel sabitler cismi `𝔽(y)`: `MvPolynomial ℕ K`'nin kesir cismi. -/
abbrev SymField (K : Type*) [Field K] := FractionRing (MvPolynomial ℕ K)

/-- `𝔽[y] → 𝔽(y)` gömmesi. -/
noncomputable abbrev symEmbed : MvPolynomial ℕ K →+* SymField K :=
  algebraMap (MvPolynomial ℕ K) (SymField K)

theorem symEmbed_injective : Function.Injective (symEmbed (K := K)) :=
  IsFractionRing.injective (MvPolynomial ℕ K) (SymField K)

/-- `𝔽` karakteristik 0 ise `𝔽(y)` de öyledir (sonraki maddeler karakteristik 0 ister). -/
instance [CharZero K] : CharZero (SymField K) :=
  charZero_of_injective_ringHom (f := symEmbed (K := K)) symEmbed_injective

variable (S : ℕ → Prop) [DecidablePred S]

/-- **Simgesel kısıtlama**: seçilmeyen `x_j` yerine `y_j ∈ 𝔽(y)` konur. -/
noncomputable def restrictSym (F : Formula K) : Formula (SymField K) :=
  F.restrict S (symEmbed.comp C) (fun j => symEmbed (X j))

/-- Değişkenleri ayırma: `x_j ↦ x_j` (`S j`), `x_j ↦ y_j` (değilse); `𝔽[x] → 𝔽[y][x]`. -/
noncomputable def splitHom : MvPolynomial ℕ K →+* MvPolynomial ℕ (MvPolynomial ℕ K) :=
  eval₂Hom (C.comp C) (fun j => if S j then X j else C (X j))

/-- Ayırmanın sol tersi: `x_j ↦ x_j`, `y_j ↦ x_j`. -/
noncomputable def joinHom : MvPolynomial ℕ (MvPolynomial ℕ K) →+* MvPolynomial ℕ K :=
  eval₂Hom (RingHom.id _) X

theorem joinHom_comp_splitHom : (joinHom (K := K)).comp (splitHom S) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [joinHom, splitHom]
  · intro i
    by_cases h : S i <;> simp [joinHom, splitHom, h]

theorem splitHom_injective : Function.Injective (splitHom (K := K) S) := by
  intro p q hpq
  have h := congrArg (joinHom (K := K)) hpq
  have e := fun r => DFunLike.congr_fun (joinHom_comp_splitHom (K := K) S) r
  simp only [RingHom.comp_apply, RingHom.id_apply] at e
  rwa [e p, e q] at h

/-- Simgesel kısıtlama = ayırma, ardından katsayıları `𝔽(y)`'ye gömme. -/
theorem restrictHom_sym :
    restrictHom S (symEmbed.comp C) (fun j => symEmbed (X j)) =
      (MvPolynomial.map (symEmbed (K := K))).comp (splitHom S) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [restrictHom, splitHom]
  · intro i
    by_cases h : S i <;> simp [restrictHom, splitHom, h]

/-- **Simgesel kısıtlamanın yerine koyması birebirdir.** -/
theorem restrictSymHom_injective :
    Function.Injective (restrictHom S ((symEmbed (K := K)).comp C) (fun j => symEmbed (X j))) := by
  rw [restrictHom_sym]
  exact (MvPolynomial.map_injective _ symEmbed_injective).comp (splitHom_injective S)

/-- **Kısıtlanmış polinom sıfır ⇔ özgün polinom sıfır** (`p ≢ 0` korunur, tersi de). -/
theorem toPoly_restrictSym_eq_zero_iff (F : Formula K) :
    (F.restrictSym S).toPoly = 0 ↔ F.toPoly = 0 := by
  rw [restrictSym, toPoly_restrict]
  constructor
  · intro h
    exact restrictSymHom_injective S (h.trans (map_zero _).symm)
  · intro h
    rw [h, map_zero]

/-- **Seçilenlerin çarpımına bölünme korunur.** -/
theorem prod_X_dvd_restrictSym (F : Formula K) (T : Finset ℕ) (hT : ∀ i ∈ T, S i)
    (h : (∏ i ∈ T, X i) ∣ F.toPoly) : (∏ i ∈ T, X i) ∣ (F.restrictSym S).toPoly := by
  rw [restrictSym, toPoly_restrict]
  have h' := map_dvd (restrictHom S ((symEmbed (K := K)).comp C) (fun j => symEmbed (X j))) h
  rw [map_prod] at h'
  have hprod : ∏ i ∈ T,
      restrictHom S ((symEmbed (K := K)).comp C) (fun j => symEmbed (X j)) (X i) =
        ∏ i ∈ T, (X i : MvPolynomial ℕ (SymField K)) :=
    Finset.prod_congr rfl (fun i hi => by simp [restrictHom, hT i hi])
  rwa [hprod] at h'

/-- Ayırmadan sonra iki kez sabit terim almak, özgün sabit terimi verir (`y = 0`). -/
theorem constantCoeff_constantCoeff_splitHom :
    (constantCoeff (σ := ℕ) (R := K)).comp
        ((constantCoeff (σ := ℕ) (R := MvPolynomial ℕ K)).comp (splitHom S)) =
      constantCoeff := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [splitHom]
  · intro i
    by_cases h : S i <;> simp [splitHom, h]

/-- **Kısıtlama 0'da sıfır olmamayı korur**: `p(0) ≠ 0 ⇒ p(0, y) ≠ 0` (`𝔽(y)` içinde). -/
theorem constantCoeff_restrictSym_ne_zero (p : MvPolynomial ℕ K) (hp : constantCoeff p ≠ 0) :
    constantCoeff
        (restrictHom S ((symEmbed (K := K)).comp C) (fun j => symEmbed (X j)) p) ≠ 0 := by
  rw [restrictHom_sym, RingHom.comp_apply, MvPolynomial.constantCoeff_map]
  intro h0
  have hq : constantCoeff (splitHom S p) = 0 :=
    symEmbed_injective (h0.trans (map_zero _).symm)
  apply hp
  have e := DFunLike.congr_fun (constantCoeff_constantCoeff_splitHom (K := K) S) p
  simp only [RingHom.comp_apply] at e
  rw [← e, hq, map_zero]

/-- **Simgesel kısıtlama NX hipotezini korur.** -/
theorem NonzeroAtZero.restrictSym {F : Formula K} (h : F.NonzeroAtZero) :
    (F.restrictSym S).NonzeroAtZero := by
  intro G hG
  rw [Formula.restrictSym, properSubs_restrict, List.mem_map] at hG
  obtain ⟨G₀, hG₀, rfl⟩ := hG
  rw [toPoly_restrict]
  exact constantCoeff_restrictSym_ne_zero S G₀.toPoly (h G₀ hG₀)

/-- **Madde 9, birleşik biçim.** Seçilmeyen değişkenleri `𝔽(y)` sabitleri yapmak:
okuma sayısını seçilenlerde değiştirmez (ötekilerde 0); polinomu sıfırlamaz (ve sıfır olanı
sıfır bırakır); seçilenlerin çarpımına bölünmeyi ve NX hipotezini korur. -/
theorem restrictSym_preserves (F : Formula K) (T : Finset ℕ) (hT : ∀ i ∈ T, S i) :
    (∀ i, (F.restrictSym S).reads i = if S i then F.reads i else 0) ∧
      ((F.restrictSym S).toPoly = 0 ↔ F.toPoly = 0) ∧
      ((∏ i ∈ T, X i) ∣ F.toPoly → (∏ i ∈ T, X i) ∣ (F.restrictSym S).toPoly) ∧
      (F.NonzeroAtZero → (F.restrictSym S).NonzeroAtZero) :=
  ⟨fun i => reads_restrict S _ _ i F, toPoly_restrictSym_eq_zero_iff S F,
    prod_X_dvd_restrictSym S F T hT, fun h => h.restrictSym S⟩

end Symbolic

end Formula

end NexusPit
