import NexusPit.Basic
import NexusPit.RankObstruction
import NexusPit.Triangular
import NexusPit.Corollary
import NexusPit.Expansion
import NexusPit.LowerTri
import NexusPit.Formula
import NexusPit.Examples
import NexusPit.Spine
import NexusPit.Conflict
import NexusPit.Leaves
import NexusPit.SideRoot
import NexusPit.Restrict
import NexusPit.Profile
import NexusPit.Ramsey
import NexusPit.Chain
import NexusPit.Kron
import NexusPit.Bridge
import NexusPit.SlotRep
import NexusPit.Hardness
import NexusPit.Normalize
import NexusPit.Blocks
import NexusPit.Construct1
import NexusPit.Construct2
import NexusPit.Construct3
import NexusPit.Construct4
import NexusPit.Item11
import NexusPit.PIT1
import NexusPit.PIT2
import NexusPit.PIT3
import NexusPit.Cmplx1
import NexusPit.Cmplx2
import NexusPit.Cmplx3
import NexusPit.Cmplx4
import NexusPit.Item13
import NexusPit.Orig1
import NexusPit.Orig2
import NexusPit.Mach1
import NexusPit.Mach2
import NexusPit.Mach3
import NexusPit.Mach4
import NexusPit.Mach5
import NexusPit.Mach6
import NexusPit.Item14
import NexusPit.Item15

/-!
NEXUS-PIT — NX-086 Lean 4 formelleştirmesi (kök modül).

Kanıtlanmamış hiçbir araştırma iddiası `axiom` olarak EKLENMEDİ; `sorry`/`admit` YOK.

Rank engelinin varsayımsız biçimi `rank_obstruction_roabp`'dir: açılım lemması
(`coeff_roabpProd`) kanıtlandı. `rank_obstruction_mvPolynomial` ise katsayı düzeyindeki
eski biçimdir.

Alt üçgensel ≅ üst üçgensel izomorfizmi `upperLowerEquiv`'dir; yönleri karışık bloklar
için rank engeli `rank_obstruction_roabp_mixed`'dir.

Formül veri tipi `NexusPit.Formula`'dır (polinom, okuma sayısı, NX hipotezi, sıfırlama,
kaydırma).

Omurga ve yan alt ağaç seçimi (madde 7–8) formül düzeyinde `side_subtree_select`'tir:
omurga dışındaki her alt formülün polinomu seçilmiş kümeden en çok bir değişkene bağlıdır.

Genel kısıtlama (madde 9) `restrictSym_preserves`'tir: seçilmeyen değişkenler `𝔽(y)`
sabitleri olunca okuma sayıları, polinomun sıfır olmaması, seçilenlerin çarpımına bölünme ve
NX hipotezi korunur.

Tam sıralama profili ve blok ayrışması (madde 6) `profile_block_decomposition`'dır: sıralı
Ramsey (`ordered_ramsey`, açık sınır) homojen profilli bir küme seçer; AC.1 blok lemması
(`ReadProfile.block_decomposition`, m ≥ 3) katmanları bloklara ayırır. m = 2 karşı örneği
`pEx_not_block`'tur.

Madde 10–11: `representation_hardness`. `F` read-k, polinomu sıfır değil, NX hipotezini sağlıyor
ve `x_0 ⋯ x_{n-1}`'e bölünüyorsa `n < NK k` (açık sabit). Matris temsili varsayım değildir:
yuva/etiket yapısı formülden kurulur (`Construct1–4`), temsil `abstract_hardness` ile rank
engeline bağlanır. Read-5 hâli `representation_hardness_read5`.

Madde 12: `pitDecide` (deterministik white-box PIT, aşağıdan yukarı; vuruş listesi + parametre
seçimi) ve doğruluğu `pitDecide_correct : pitDecide F = true ↔ F.toPoly = 0` (karakteristik 0).

Madde 13 (`Cmplx1–4`, `Item13`): tek ortak noktalı algoritma `pitDecide2` (doğruluk
`pitDecide2_correct`), sayaçlı uygulaması `pitRun cm F` (`pitRun_fst`: sonucu `pitDecide2 F`).
Vuruş kümesi doğrudan sınırlı destekle üretilir (`hitList2`, `|·| = ∑_{j<N} C(n,j) k^j`),
`N = min (NK k) (n+1)` doygun aritmetikle hesaplanır (`satNK_eq`). Her güncellemede `t ≤ s²`,
son koordinatlar `≤ k·s³` (`prep2_coord_le`). İşlem sayısı (soyut cisim modeli)
`pit_readK_ops`, bit bedeli (ℚ, `bitCM`) `pit_readK_bits`; polinom biçimleri `*_poly`;
Read-5: `pit_read5_*`. Maliyet modeli açıktır (bkz. `Cmplx3`, `Cmplx4`); liste/kapanış
işlemleri sayılmaz, RAM düzeyinde zaman teoremi yazılmadı.

NX-094 (`Orig1–2`, `Mach1–6`, `Item14`): standart makine maliyet semantiği. Algoritma
`pitM mc F` özgün ağacı değerlendirir (temizlenmiş formül yalnız ispatta: `procIn_properSubs_corr`),
değişkenleri ardışık indislere taşır, sadeleştirilmemiş kesirlerle (`QP`) ve açık listelerle
çalışır; her temel işlem `MCost` ile bedellendirilir. Doğruluk `pitM_correct`; kesir işlemi
sayısı `pitM_arith_le` (`O(s²H + s⁵)`); standart log-maliyetli model `pitM_std_le`,
`pitM_std_poly` (sabit k için girdi boyunda polinom), Read-5 `pitM_std_read5`. Bu bir maliyet
semantiğidir; Turing makinesi/RAM yorumlayıcısı formelleştirilmedi.

NX-095 (`Item15`): bütün girdilerde çalışan karar prosedürü `pitK mc k₀ F` (read-`k₀` değilse
reddeder); `pitK_correct : (pitK mc k₀ F).fst = true ↔ F.ReadK k₀ ∧ F.toPoly = 0`,
`pitK_poly`: bütün `F` için bedel `≤ C·(inSize F + 1)^e`; Read-5 `pitK_read5`. Makine bağlantısı
(maliyet semantiği → Turing makinesi) klasik ispatla verilir, Lean'de değil (`verify/`).
-/

