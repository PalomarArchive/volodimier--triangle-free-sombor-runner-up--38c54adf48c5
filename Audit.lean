module
import Solution

#print CS.sets
#print CS.weight
#print CS.score
#print CS.multi
#print CS.part
#print Six.cut
#print Six.IsSecond
#print SimpleGraph.turanGraph
#print SimpleGraph.cycleGraph
#print SimpleGraph.CliqueFree

#check Six.first_place
#check Six.witnesses
#check Six.move_runner_up
#check Six.deletion_runner_up
#check Six.pentagon
#check Six.cutoff_eight
#check Six.boundary_51

-- Connected/Balance.lean
#print axioms CS.two_sum
#print axioms CS.balanced_sums
#print axioms CS.split_sum
#print axioms CS.moved_sum
#print axioms CS.pair_drop
#print axioms CS.balance_sum_capped
#print axioms CS.balance_sum

-- Connected/Clone.lean
#print axioms CS.clone_bound

-- Connected/Correction.lean
#print axioms CS.shifted_antitone
#print axioms CS.correction_antitone
#print axioms CS.shifted_correction
#print axioms CS.correction

-- Connected/Counts.lean
#print axioms CS.mem_sets_iff
#print axioms CS.mem_sets_two
#print axioms CS.m_two
#print axioms CS.Q_two
#print axioms CS.cap_le
#print axioms CS.cap_multi_eq

-- Connected/Deletion.lean
#print axioms CS.joint_partition
#print axioms CS.deletion

-- Connected/Domination.lean
#print axioms CS.dominate

-- Connected/Edge.lean
#print axioms CS.gap_two
#print axioms CS.edge_z_two

-- Connected/EdgeCube.lean
#print axioms CS.edge_degree_sum
#print axioms CS.edge_degree_eq
#print axioms CS.degree_cube_gap
#print axioms CS.edge_turan_lower
#print axioms CS.edge_z_exists
#print axioms CS.edge_z_bounded

-- Connected/Gap.lean
#print axioms CS.Z_gap
#print axioms CS.choose_mul
#print axioms CS.phi_gap
#print axioms CS.gap_large
#print axioms CS.labelled_gap

-- Connected/Iso.lean
#print axioms CS.score_iso
#print axioms CS.edges_iso

-- Connected/Model.lean
#print axioms CS.multi_degree
#print axioms CS.sum_part
#print axioms CS.sum_multi
#print axioms CS.multi_degree_sum
#print axioms CS.degrees_balanced
#print axioms CS.turan_colors
#print axioms CS.colors_balanced
#print axioms CS.multi_degree_lower

-- Connected/Moment.lean
#print axioms CS.centred_identity
#print axioms CS.upper_weight
#print axioms CS.centred_le
#print axioms CS.m_le
#print axioms CS.upper_score

-- Connected/Nonneg.lean
#print axioms CS.turan_nonneg

-- Connected/PartMoment.lean
#print axioms CS.multi_Z_bound

-- Connected/SharpPairs.lean
#print axioms CS.parts_two
#print axioms CS.edges_multi_two
#print axioms CS.weight_multi_two
#print axioms CS.score_multi_two

-- Connected/Shifted.lean
#print axioms CS.shifted_phi

-- Connected/Uniqueness.lean
#print axioms CS.gap_constant_pos
#print axioms CS.lower_transfer
#print axioms CS.edge_deficit_pos
#print axioms CS.unique_of_lower

-- Connected/Whole.lean
#print axioms CS.whole_moment
#print axioms CS.whole_score
#print axioms CS.whole_example

-- Six/All.lean
#print axioms Six.criteria

-- Six/Approx.lean
#print axioms Six.approx_multi
#print axioms Six.approx_cut

-- Six/Bin.lean
#print axioms Six.J_upper
#print axioms Six.J_lower

-- Six/BinBasic.lean
#print axioms Six.bin_nonneg
#print axioms Six.bin_pos
#print axioms Six.bin_zero
#print axioms Six.bin_diag
#print axioms Six.bin_next
#print axioms Six.bin_step
#print axioms Six.bin_mph
#print axioms Six.bin_pascal
#print axioms Six.gapEven_formula
#print axioms Six.gapOdd_formula
#print axioms Six.bin_cancellation

-- Six/BinGap.lean
#print axioms Six.bin_H_scale
#print axioms Six.gapEven_lt
#print axioms Six.gapOdd_lt

-- Six/BinRatio.lean
#print axioms Six.bin_P_even
#print axioms Six.bin_P_odd
#print axioms Six.bin_H_odd
#print axioms Six.bin_P_low

-- Six/Bounds.lean
#print axioms Six.bracket_full
#print axioms Six.bracket_cut

-- Six/Classification.lean
#print axioms Six.general_case
#print axioms Six.cycle_case

-- Six/ClassificationBase.lean
#print axioms Six.f_of_iso
#print axioms Six.Compared.of_iso
#print axioms Six.Compared.of_lt
#print axioms Six.Compared.of_step
#print axioms Six.graph_alternatives

-- Six/Envelope.lean
#print axioms Six.envelope

-- Six/FiniteForms.lean
#print axioms Six.u_multi
#print axioms Six.u_cut

-- Six/FiniteFormsFast.lean
#print axioms Six.quickC_eq
#print axioms Six.rootN_bounds
#print axioms Six.groupsN_bounds
#print axioms Six.fullN_bounds
#print axioms Six.cutN_bounds

-- Six/Large.lean
#print axioms Six.large_even_compare
#print axioms Six.large_odd_compare
#print axioms Six.large_criteria

-- Six/LargeCore.lean
#print axioms Six.large_b1_le_b0
#print axioms Six.large_even_loss
#print axioms Six.large_odd_id
#print axioms Six.large_odd_loss
#print axioms Six.large_far

-- Six/Loss.lean
#print axioms Six.loss_excluded
#print axioms Six.loss_multi
#print axioms Six.loss_cut

-- Six/LossBounds.lean
#print axioms Six.loss_old_nonneg
#print axioms Six.loss_old_lower
#print axioms Six.loss_old_upper
#print axioms Six.loss_new_upper
#print axioms Six.loss_new_lower
#print axioms Six.loss_even

-- Six/LossFamilies.lean
#print axioms Six.mem_sideOf
#print axioms Six.card_sideOf
#print axioms Six.mem_excluded
#print axioms Six.excluded_multi
#print axioms Six.side_disjoint
#print axioms Six.mem_detached
#print axioms Six.detached_disjoint
#print axioms Six.detached_equal_two
#print axioms Six.old_new_disjoint
#print axioms Six.excluded_cut

-- Six/LossFast.lean
#print axioms Six.lossN_full
#print axioms Six.lossN_cut

-- Six/LossShape.lean
#print axioms Six.cut_swap
#print axioms Six.cut_adj_iff
#print axioms Six.cut_degree

-- Six/Mom.lean
#print axioms Six.u_move
#print axioms Six.u_even
#print axioms Six.u_odd

-- Six/MomCenter.lean
#print axioms Six.momErr_nonneg
#print axioms Six.mom_identity
#print axioms Six.momErr_uniform
#print axioms Six.momErr_bounds

-- Six/MomSample.lean
#print axioms Six.sample_moment
#print axioms Six.sample_second

-- Six/MomScale.lean
#print axioms Six.mom_scaled_upper
#print axioms Six.mom_scaled_lower
#print axioms Six.mom_odd_moved
#print axioms Six.mom_odd_deleted
#print axioms Six.mom_even_moved

-- Six/MomValues.lean
#print axioms Six.mom_multi
#print axioms Six.mom_cut

-- Six/Reduce.lean
#print axioms Six.red_moment_loss
#print axioms Six.red_turan_moment
#print axioms Six.nonbip_loss
#print axioms Six.reduction

-- Six/ReduceCycle.lean
#print axioms Six.cycle5_free
#print axioms Six.cycle5_not_turan
#print axioms Six.cycle5_pair
#print axioms Six.cycle5_triple
#print axioms Six.cycle5_four
#print axioms Six.cycle5_five

-- Six/ReduceDefs.lean
#print axioms Six.red_turan_product

-- Six/ReduceFive.lean
#print axioms Six.bip_four
#print axioms Six.nonbip_five

-- Six/ReduceNonbip.lean
#print axioms Six.outside_edge
#print axioms Six.no_common
#print axioms Six.nonbip_deficit
#print axioms Six.nonbip_Z
#print axioms Six.nonbip_degree
#print axioms Six.nonbip_seven

-- Six/Structure.lean
#print axioms Six.near_parts

-- Six/StructureIso.lean
#print axioms Six.exists_parts
#print axioms Six.same_sizes_iso
#print axioms Six.balanced_iso
#print axioms Six.same_cut_iso
#print axioms Six.candidates

-- Six/StructureSeven.lean
#print axioms Six.nonbip_seven_small

-- Six/StructureStrict.lean
#print axioms Six.multi_centres
#print axioms Six.cut_centres
#print axioms Six.Centres.covers
#print axioms Six.subgraph_strict
#print axioms Six.subgraph_compare

-- Six/Table.lean
#print axioms Six.table_criteria

-- Six/TableCheck.lean
#print axioms Six.finite_table

-- Solution.lean
#print axioms Six.first_place
#print axioms Six.witnesses
#print axioms Six.move_runner_up
#print axioms Six.deletion_runner_up
#print axioms Six.pentagon
#print axioms Six.cutoff_eight
#print axioms Six.boundary_51

-- Structure projections and compiler-generated equations
#print axioms CS.N.eq_1
#print axioms CS.Q.congr_simp
#print axioms CS.Q.eq_1
#print axioms CS.Z.congr_simp
#print axioms CS.Z.eq_1
#print axioms CS.b.eq_1
#print axioms CS.colors.congr_simp
#print axioms CS.colors.eq_1
#print axioms CS.edges.congr_simp
#print axioms CS.edges.eq_1
#print axioms CS.m.eq_1
#print axioms CS.moved.eq_1
#print axioms CS.multi.eq_1
#print axioms CS.part.eq_1
#print axioms CS.score.congr_simp
#print axioms CS.score.eq_1
#print axioms CS.sets.eq_1
#print axioms CS.weight.congr_simp
#print axioms CS.weight.eq_1
#print axioms Six.Bracket.eq_1
#print axioms Six.Criteria.erase
#print axioms Six.Criteria.far
#print axioms Six.Criteria.five
#print axioms Six.Criteria.move
#print axioms Six.Criteria.oddCycle
#print axioms Six.Criteria.seven
#print axioms Six.b0.eq_1
#print axioms Six.b1.eq_1
#print axioms Six.blockOK.eq_1
#print axioms Six.blockOK.eq_2
#print axioms Six.blockOK.eq_def
#print axioms Six.cut.eq_1
#print axioms Six.cutN.eq_1
#print axioms Six.cutU.eq_1
#print axioms Six.detached.eq_1
#print axioms Six.entryOK.eq_1
#print axioms Six.excluded.eq_1
#print axioms Six.f.congr_simp
#print axioms Six.f.eq_1
#print axioms Six.fastFact.eq_1
#print axioms Six.fastFact.eq_2
#print axioms Six.fastFact.eq_def
-- The audit intentionally includes generated match equations.
set_option linter.auxLemma false in
#print axioms Six.fastFact.match_1.congr_eq_1
-- The audit intentionally includes generated match equations.
set_option linter.auxLemma false in
#print axioms Six.fastFact.match_1.congr_eq_2
#print axioms Six.fiveOK.eq_1
#print axioms Six.fullLossN.eq_1
#print axioms Six.groups.eq_1
#print axioms Six.groupsN.eq_1
#print axioms Six.groupsN.eq_2
#print axioms Six.groupsN.eq_def
#print axioms Six.h0.eq_1
#print axioms Six.h1.eq_1
#print axioms Six.loss.congr_simp
#print axioms Six.loss.eq_1
#print axioms Six.lossDecrease.eq_1
#print axioms Six.lossN.eq_1
#print axioms Six.lossRMS.eq_1
#print axioms Six.momErr.congr_simp
#print axioms Six.momOne.congr_simp
#print axioms Six.momShift.congr_simp
#print axioms Six.momShift.eq_1
#print axioms Six.momTwo.congr_simp
#print axioms Six.moveWins.eq_1
#print axioms Six.numOne.eq_1
#print axioms Six.numTwo.eq_1
#print axioms Six.prizeOK.eq_1
#print axioms Six.rootN.eq_1
#print axioms Six.rowOK.eq_1
#print axioms Six.rowOK.eq_2
#print axioms Six.rowOK.eq_def
-- The audit intentionally includes generated match equations.
set_option linter.auxLemma false in
#print axioms Six.rowOK.match_1.congr_eq_1
-- The audit intentionally includes generated match equations.
set_option linter.auxLemma false in
#print axioms Six.rowOK.match_1.congr_eq_2
#print axioms Six.sevenOK.eq_1
#print axioms Six.sideOf.eq_1
#print axioms Six.sumN.eq_1
#print axioms Six.tableScale.eq_1
#print axioms Six.u.congr_simp
#print axioms Six.u.eq_1
