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
Her teoremin hangi aksiyomlara dayandığını yazdırır (`lake env lean NexusPit/Axioms.lean`).
-/

#print axioms NexusPit.ordProd_add
#print axioms NexusPit.linearIndependent_of_triangular
#print axioms NexusPit.ordProd_hole
#print axioms NexusPit.rank_obstruction_normalized
#print axioms NexusPit.rank_obstruction
#print axioms NexusPit.coeff_eq_zero_of_prod_X_dvd
#print axioms NexusPit.rank_obstruction_mvPolynomial
#print axioms NexusPit.finrank_upperTri
#print axioms NexusPit.finrank_upperTri_tensor
#print axioms NexusPit.finrank_upperTri_piTensor
#print axioms NexusPit.rank_obstruction_triangular
#print axioms NexusPit.rank_obstruction_read5
#print axioms NexusPit.coeff_mul_single_var
#print axioms NexusPit.coeff_roabpProd
#print axioms NexusPit.coeff_roabpPoly
#print axioms NexusPit.coeff_eq_zero_of_X_dvd
#print axioms NexusPit.rank_obstruction_roabp
#print axioms NexusPit.rank_obstruction_roabp_triangular
#print axioms NexusPit.rank_obstruction_roabp_read5
#print axioms NexusPit.mem_upperTri_iff_transpose
#print axioms NexusPit.map_upperTri
#print axioms NexusPit.upperLowerEquiv
#print axioms NexusPit.finrank_lowerTri
#print axioms NexusPit.finrank_triBlock
#print axioms NexusPit.finrank_triBlock_piTensor
#print axioms NexusPit.rank_obstruction_roabp_mixed
#print axioms NexusPit.Formula.degreeOf_toPoly_le
#print axioms NexusPit.Formula.degreeOf_le_of_readK
#print axioms NexusPit.Formula.toPoly_zeroVars
#print axioms NexusPit.Formula.constantCoeff_zeroVars
#print axioms NexusPit.Formula.NonzeroAtZero.zeroVars
#print axioms NexusPit.Formula.toPoly_shift
#print axioms NexusPit.Formula.constantCoeff_shift
#print axioms NexusPit.Formula.nonzeroAtZero_shift_iff
#print axioms NexusPit.Formula.ReadK.zeroVars
#print axioms NexusPit.Formula.ReadK.shift
#print axioms NexusPit.exampleXY_toPoly
#print axioms NexusPit.exampleXY_readK
#print axioms NexusPit.exampleXY_nonzeroAtZero
#print axioms NexusPit.lcp_eq_of_prefix
#print axioms NexusPit.side_subtree_unique
#print axioms NexusPit.side_subtree_card_le_one
#print axioms NexusPit.heavy_step
#print axioms NexusPit.heavy_path
#print axioms NexusPit.exists_independent
#print axioms NexusPit.conflict_degree_le
#print axioms NexusPit.exists_box_independent
#print axioms NexusPit.side_subtree_total_le
#print axioms NexusPit.Formula.reads_eq_countP
#print axioms NexusPit.Formula.leafList_prefix
#print axioms NexusPit.Formula.mem_leafList_subAt
#print axioms NexusPit.Formula.subAt_mem_properSubs
#print axioms NexusPit.Formula.vars_toPoly_subset
#print axioms NexusPit.Formula.spine_select
#print axioms NexusPit.Formula.spine_select_iter
#print axioms NexusPit.Formula.side_subtree_vars_card_le
#print axioms NexusPit.Formula.sideRoot_isSome
#print axioms NexusPit.Formula.sideRoot_append
#print axioms NexusPit.Formula.sideRoot_eq_some
#print axioms NexusPit.Formula.sideRoot_eq_none
#print axioms NexusPit.Formula.sideBox_card_le
#print axioms NexusPit.Formula.sideBox_mem_card_le
#print axioms NexusPit.Formula.side_subtree_vars_inter_card_le
#print axioms NexusPit.Formula.side_subtree_select
#print axioms NexusPit.Formula.mem_leafPos
#print axioms NexusPit.Formula.length_leafPos
#print axioms NexusPit.Formula.leafEnum_mem
#print axioms NexusPit.Formula.leafEnum_cover
#print axioms NexusPit.Formula.side_subtree_leaves_inter_card_le
#print axioms NexusPit.Formula.side_subtree_select_readK
#print axioms NexusPit.exampleXY_reads_pos
#print axioms NexusPit.exampleXY_side_subtree_select
#print axioms NexusPit.Formula.reads_restrict
#print axioms NexusPit.Formula.ReadK.restrict
#print axioms NexusPit.Formula.subs_restrict
#print axioms NexusPit.Formula.properSubs_restrict
#print axioms NexusPit.Formula.toPoly_restrict
#print axioms NexusPit.Formula.symEmbed_injective
#print axioms NexusPit.Formula.joinHom_comp_splitHom
#print axioms NexusPit.Formula.splitHom_injective
#print axioms NexusPit.Formula.restrictHom_sym
#print axioms NexusPit.Formula.restrictSymHom_injective
#print axioms NexusPit.Formula.toPoly_restrictSym_eq_zero_iff
#print axioms NexusPit.Formula.prod_X_dvd_restrictSym
#print axioms NexusPit.Formula.constantCoeff_constantCoeff_splitHom
#print axioms NexusPit.Formula.constantCoeff_restrictSym_ne_zero
#print axioms NexusPit.Formula.NonzeroAtZero.restrictSym
#print axioms NexusPit.Formula.restrictSym_preserves
#print axioms NexusPit.Formula.instCharZeroSymField
#print axioms NexusPit.exampleXY_restrictSym
#print axioms NexusPit.exampleXY_restrictSym_nonzeroAtZero
#print axioms NexusPit.exists_three
#print axioms NexusPit.ReadProfile.trichotomy
#print axioms NexusPit.ReadProfile.SepAt.lt
#print axioms NexusPit.ReadProfile.not_fwd_bwd
#print axioms NexusPit.ReadProfile.not_bwd_fwd
#print axioms NexusPit.ReadProfile.run_dir
#print axioms NexusPit.ReadProfile.fwd_run
#print axioms NexusPit.ReadProfile.bwd_run
#print axioms NexusPit.ReadProfile.block_order
#print axioms NexusPit.ReadProfile.block_lemma
#print axioms NexusPit.ReadProfile.exists_block
#print axioms NexusPit.ReadProfile.block_decomposition
#print axioms NexusPit.pEx_profile
#print axioms NexusPit.pEx_fwd
#print axioms NexusPit.pEx_not_block
#print axioms NexusPit.chainBound_le
#print axioms NexusPit.exists_chain
#print axioms NexusPit.ordered_ramsey
#print axioms NexusPit.ramsey_bound_le_nx
#print axioms NexusPit.card_profile_colors
#print axioms NexusPit.exists_homogeneous_profile
#print axioms NexusPit.profile_block_decomposition
#print axioms NexusPit.Formula.spineMat_mulVec
#print axioms NexusPit.Formula.toPoly_eq_spine
#print axioms NexusPit.Formula.spineMat_append
#print axioms NexusPit.Formula.spineMat_bottom
#print axioms NexusPit.Formula.constantCoeff_spineMat_00
#print axioms NexusPit.Formula.isUnit_spineMat_zero
#print axioms NexusPit.Formula.spineGates_spec
#print axioms NexusPit.piKron_mul
#print axioms NexusPit.piKron_one
#print axioms NexusPit.piKron_list_prod
#print axioms NexusPit.piKron_transpose_mix
#print axioms NexusPit.ordProd_eq_list_prod
#print axioms NexusPit.coeff_matPolyHom
#print axioms NexusPit.eq_sum_univariate
#print axioms NexusPit.rank_obstruction_matPoly
#print axioms NexusPit.one_mem_Rep
#print axioms NexusPit.C_mem_Rep
#print axioms NexusPit.Rep_mono
#print axioms NexusPit.Rep_mul
#print axioms NexusPit.entry_mem_Rep
#print axioms NexusPit.Rep_congr
#print axioms NexusPit.exists_coeff_of_mem_Rep
#print axioms NexusPit.chain_step
#print axioms NexusPit.branch_step
#print axioms NexusPit.Formula.rep
#print axioms NexusPit.Formula.list_prod_gate
#print axioms NexusPit.Formula.group_step
#print axioms NexusPit.Formula.slotProd_eq_prod
#print axioms NexusPit.Formula.labProd_in
#print axioms NexusPit.Formula.gateUnits_of
#print axioms NexusPit.Formula.labProd_unit
#print axioms NexusPit.isUnit_piKron
#print axioms NexusPit.Formula.abstract_hardness
#print axioms NexusPit.Formula.toPoly_norm
#print axioms NexusPit.Formula.ReadK.norm
#print axioms NexusPit.Formula.wellFormed_norm
#print axioms NexusPit.Formula.NonzeroAtZero.norm
#print axioms NexusPit.Formula.WellFormed.restrict
#print axioms NexusPit.ReadProfile.bstart_mono
#print axioms NexusPit.ReadProfile.bstart_eq_of_joined
#print axioms NexusPit.ReadProfile.read_order
#print axioms NexusPit.Formula.subAt_restrict
#print axioms NexusPit.Formula.mem_leafList_restrict
#print axioms NexusPit.Formula.restrict_const_of_no_sel
#print axioms NexusPit.Formula.restrict_supported
#print axioms NexusPit.Formula.mem_used_imp
#print axioms NexusPit.Formula.mem_labs_imp
#print axioms NexusPit.Formula.readAt_unique
#print axioms NexusPit.Formula.card_readNodes_le_reads
#print axioms NexusPit.Formula.pos_strictMono
#print axioms NexusPit.Formula.pos_layer
#print axioms NexusPit.Formula.mono_near
#print axioms NexusPit.Formula.linkOK_construct
#print axioms NexusPit.Formula.disjoint_construct
#print axioms NexusPit.Formula.labMono_construct
#print axioms NexusPit.Formula.local_construct
#print axioms NexusPit.Formula.hardness_of_structure
#print axioms NexusPit.Formula.reads_pos_of_X_dvd
#print axioms NexusPit.Formula.endNode_unique
#print axioms NexusPit.Formula.card_endVars_le
#print axioms NexusPit.Formula.representation_hardness
#print axioms NexusPit.Formula.representation_hardness_read5
#print axioms NexusPit.exampleXY_hardness
#print axioms NexusPit.Formula.representation_hardness_set
#print axioms NexusPit.Formula.coeff_killOut
#print axioms NexusPit.Formula.small_support
#print axioms NexusPit.Formula.exists_grid_nonzero
#print axioms NexusPit.Formula.hitting_point
#print axioms NexusPit.Formula.pit_criterion
#print axioms NexusPit.Formula.evalF_eq
#print axioms NexusPit.Formula.toPoly_combineAdd
#print axioms NexusPit.Formula.toPoly_combineMul
#print axioms NexusPit.Formula.exists_good_param
#print axioms NexusPit.Formula.mem_hitList_of_grid
#print axioms NexusPit.Formula.readK_maxReads
#print axioms NexusPit.Formula.pitDecide_correct
#print axioms NexusPit.exampleXY_pit
#print axioms NexusPit.Formula.mem_hitList2
#print axioms NexusPit.Formula.length_hitList2
#print axioms NexusPit.Formula.length_hitList2_le
#print axioms NexusPit.Formula.le_of_mem_hitList2
#print axioms NexusPit.Formula.satPow_sat
#print axioms NexusPit.Formula.satTowerC_fst
#print axioms NexusPit.Formula.satChainC_sat
#print axioms NexusPit.Formula.card_colorT
#print axioms NexusPit.Formula.satNK_eq
#print axioms NexusPit.Formula.satNK_steps_le
#print axioms NexusPit.Formula.neff_eq
#print axioms NexusPit.Formula.lt_neff_iff
#print axioms NexusPit.Formula.totalDegree_line_le
#print axioms NexusPit.Formula.exists_good_param_le
#print axioms NexusPit.Formula.gate2_spec
#print axioms NexusPit.Formula.prep2_spec
#print axioms NexusPit.Formula.pitDecide2_correct
#print axioms NexusPit.Formula.prep2_fst_eq_proc
#print axioms NexusPit.Formula.evalC_fst
#print axioms NexusPit.Formula.findC_fst
#print axioms NexusPit.Formula.allC_fst
#print axioms NexusPit.Formula.gate2C_fst
#print axioms NexusPit.Formula.prep2C_fst
#print axioms NexusPit.Formula.pitRun_fst
#print axioms NexusPit.Formula.gate2_snd_cases
#print axioms NexusPit.Formula.gate2_snd_le
#print axioms NexusPit.Formula.gate2C_cost
#print axioms NexusPit.Formula.prep2C_cost
#print axioms NexusPit.Formula.pitRun_cost
#print axioms NexusPit.Formula.pitRun_unit_le
#print axioms NexusPit.Formula.unit_arith
#print axioms NexusPit.Formula.pitRun_unit_poly
#print axioms NexusPit.Formula.prep2_coord_le
#print axioms NexusPit.Formula.wt_mul
#print axioms NexusPit.Formula.wt_add
#print axioms NexusPit.Formula.bits_le
#print axioms NexusPit.Formula.wt_evalAt_le
#print axioms NexusPit.Formula.evalC_cost_le
#print axioms NexusPit.Formula.toPoly_proc
#print axioms NexusPit.Formula.wt_of_proc_const
#print axioms NexusPit.Formula.Wt_affineApply
#print axioms NexusPit.Formula.Wt_combineAdd_le
#print axioms NexusPit.Formula.Wt_combineMul_le
#print axioms NexusPit.Formula.Wt_proc
#print axioms NexusPit.Formula.affineApplyC_cost
#print axioms NexusPit.Formula.combineAddC_cost
#print axioms NexusPit.Formula.combineMulC_cost
#print axioms NexusPit.Formula.size_B_le
#print axioms NexusPit.Formula.pitRun_bit_le
#print axioms NexusPit.Formula.pit_readK_ops
#print axioms NexusPit.Formula.pit_readK_ops_poly
#print axioms NexusPit.Formula.pit_readK_bits
#print axioms NexusPit.Formula.pit_readK_bits_poly
#print axioms NexusPit.Formula.pit_read5_ops
#print axioms NexusPit.Formula.pit_read5_bits
#print axioms NexusPit.Formula.pit_read5_ops_poly
#print axioms NexusPit.Formula.pit_read5_bits_poly
#print axioms NexusPit.exampleXY_pit2
#print axioms NexusPit.Formula.toPoly_relabel_eq_zero_iff
#print axioms NexusPit.Formula.readK_relabel
#print axioms NexusPit.Formula.mem_pts
#print axioms NexusPit.Formula.length_pts_le
#print axioms NexusPit.Formula.proc_subs_corr
#print axioms NexusPit.Formula.procIn_properSubs_corr
#print axioms NexusPit.Formula.toPoly_procIn
#print axioms NexusPit.Formula.readK_procIn
#print axioms NexusPit.Formula.gate3_spec
#print axioms NexusPit.Formula.prep3_spec
#print axioms NexusPit.Formula.pitOrig_correct
#print axioms NexusPit.Formula.val_qadd
#print axioms NexusPit.Formula.val_qmul
#print axioms NexusPit.Formula.W_qadd
#print axioms NexusPit.Formula.W_qmul
#print axioms NexusPit.Formula.val_evalM
#print axioms NexusPit.Formula.W_evalM
#print axioms NexusPit.Formula.evalM_cost_le
#print axioms NexusPit.Formula.testM_fst
#print axioms NexusPit.Formula.testM_cost_le
#print axioms NexusPit.Formula.addPM_cost_le
#print axioms NexusPit.Formula.linePM_cost_le
#print axioms NexusPit.Formula.gate3_cases
#print axioms NexusPit.Formula.prep3_struct
#print axioms NexusPit.Formula.gateM_fst
#print axioms NexusPit.Formula.prepM_fst
#print axioms NexusPit.Formula.gateM_cost_le
#print axioms NexusPit.Formula.prepM_cost_le
#print axioms NexusPit.Formula.gate_poly
#print axioms NexusPit.Formula.pitStd_correct
#print axioms NexusPit.Formula.pitM_fst
#print axioms NexusPit.Formula.pitM_correct
#print axioms NexusPit.Formula.readK_kOf
#print axioms NexusPit.Formula.labelsM_cost
#print axioms NexusPit.Formula.uniqM_cost
#print axioms NexusPit.Formula.relabelM_cost
#print axioms NexusPit.Formula.readsM_cost
#print axioms NexusPit.Formula.kOfAux_cost
#print axioms NexusPit.Formula.neffM_cost
#print axioms NexusPit.Formula.ptsM_cost
#print axioms NexusPit.Formula.pitM_cost_le
#print axioms NexusPit.Formula.stdMC_bnd
#print axioms NexusPit.Formula.pitM_std_le
#print axioms NexusPit.Formula.pitM_arith_le
#print axioms NexusPit.Formula.kStd_le
#print axioms NexusPit.Formula.totB_le
#print axioms NexusPit.Formula.cStd_le
#print axioms NexusPit.Formula.pitM_std_poly
#print axioms NexusPit.Formula.pitM_std_read5
#print axioms NexusPit.Formula.readK_iff_kStd
#print axioms NexusPit.Formula.pitK_correct
#print axioms NexusPit.Formula.bStd_le'
#print axioms NexusPit.Formula.cStd_le'
#print axioms NexusPit.Formula.pitM_std_bound'
#print axioms NexusPit.Formula.prefix_cost_le
#print axioms NexusPit.Formula.pitK_poly
#print axioms NexusPit.Formula.pitK_read5
