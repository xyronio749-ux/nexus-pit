import NexusPit

/-!
NX-096 — Ana teoremlerin tam ifadeleri, kullanılan tanımlar ve aksiyomlar (salt okuma).
Çalıştırma (proje kökünde): `lake env lean verify/NX096/Export.lean`
Kaynak dosyalara dokunmaz; yalnız derlenmiş ortamı sorgular.
-/

open NexusPit NexusPit.Formula

set_option pp.unicode.fun true
set_option pp.proofs false

-- ===================== TANIMLAR =====================
#print NexusPit.Formula
#print NexusPit.Formula.reads
#print NexusPit.Formula.ReadK
#print NexusPit.Formula.toPoly
#print NexusPit.Formula.subs
#print NexusPit.Formula.properSubs
#print NexusPit.Formula.NonzeroAtZero
#print NexusPit.Formula.NK
#print NexusPit.Formula.ramseyN
#print NexusPit.Formula.Bnd
#print NexusPit.Formula.evalF
#print NexusPit.Formula.pitOrig
#print NexusPit.Formula.prep3
#print NexusPit.Formula.gate3
#print NexusPit.Formula.pts
#print NexusPit.Formula.neff
#print NexusPit.Formula.scanBound
#print NexusPit.Formula.maxReads
-- saf (maliyetsiz) karar fonksiyonu ve parçaları (TM_PROOF.md bunu benzetir)
#print NexusPit.Formula.pitStd
#print NexusPit.Formula.labels
#print NexusPit.Formula.uniq
#print NexusPit.Formula.relabel
#print NexusPit.Formula.kOf
#print NexusPit.Formula.kStd
#print NexusPit.Formula.GOf
#print NexusPit.Formula.nOf
#print NexusPit.Formula.bStd
#print NexusPit.Formula.E0
#print NexusPit.Formula.satNKC
#print NexusPit.Formula.addP
#print NexusPit.Formula.lineP
#print NexusPit.Formula.evalL
#print NexusPit.Formula.Inv3

-- ===================== ANA TEOREMLER =====================
#check @NexusPit.Formula.representation_hardness_set
#check @NexusPit.Formula.representation_hardness
#check @NexusPit.Formula.representation_hardness_read5
#check @NexusPit.Formula.small_support
#check @NexusPit.Formula.exists_grid_nonzero
#check @NexusPit.Formula.pit_criterion
#check @NexusPit.Formula.exists_good_param_le
#check @NexusPit.Formula.toPoly_procIn
#check @NexusPit.Formula.readK_procIn
#check @NexusPit.Formula.procIn_properSubs_corr
#check @NexusPit.Formula.gate3_spec
#check @NexusPit.Formula.prep3_spec
#check @NexusPit.Formula.pitOrig_correct
#check @NexusPit.Formula.length_pts_le
#check @NexusPit.Formula.mem_pts
#check @NexusPit.Formula.lt_neff_iff
#check @NexusPit.Formula.pitDecide_correct
#check @NexusPit.Formula.pitK_correct
#check @NexusPit.Formula.pitK_poly
#check @NexusPit.Formula.pitK_read5
-- sayaçsız zincirin dayandığı teoremler
#check @NexusPit.Formula.pitStd_correct
#check @NexusPit.Formula.readK_iff_kStd
#check @NexusPit.Formula.bStd_le'
#check @NexusPit.Formula.satNK_eq
#check @NexusPit.Formula.neff_eq
#check @NexusPit.Formula.toPoly_relabel_eq_zero_iff
#check @NexusPit.Formula.readK_relabel

-- ===================== THEOREM_MAP.md'de anılan diğer adlar (var olduklarının kanıtı) ======
#check @NexusPit.rank_obstruction_roabp
#check @NexusPit.rank_obstruction_roabp_mixed
#check @NexusPit.finrank_triBlock_piTensor
#check @NexusPit.Formula.side_subtree_select_readK
#check @NexusPit.Formula.spine_select_iter
#check @NexusPit.ordered_ramsey
#check @NexusPit.ReadProfile.block_decomposition
#check @NexusPit.profile_block_decomposition
#check @NexusPit.Formula.abstract_hardness
#check @NexusPit.Formula.hardness_of_structure
#check @NexusPit.Formula.toPoly_zeroVars
#check @NexusPit.Formula.constantCoeff_zeroVars
#check @NexusPit.Formula.reads_zeroVars_le
#check @NexusPit.Formula.lt_neff_iff

-- ===================== AKSİYOMLAR =====================
#print axioms NexusPit.Formula.representation_hardness_set
#print axioms NexusPit.Formula.representation_hardness
#print axioms NexusPit.Formula.representation_hardness_read5
#print axioms NexusPit.Formula.small_support
#print axioms NexusPit.Formula.exists_grid_nonzero
#print axioms NexusPit.Formula.pit_criterion
#print axioms NexusPit.Formula.exists_good_param_le
#print axioms NexusPit.Formula.gate3_spec
#print axioms NexusPit.Formula.prep3_spec
#print axioms NexusPit.Formula.pitOrig_correct
#print axioms NexusPit.Formula.length_pts_le
#print axioms NexusPit.Formula.lt_neff_iff
#print axioms NexusPit.Formula.pitDecide_correct
#print axioms NexusPit.Formula.pitK_correct
#print axioms NexusPit.Formula.pitK_poly
#print axioms NexusPit.Formula.pitK_read5
#print axioms NexusPit.Formula.pitStd_correct
#print axioms NexusPit.Formula.readK_iff_kStd
#print axioms NexusPit.Formula.bStd_le'
#print axioms NexusPit.Formula.satNK_eq
