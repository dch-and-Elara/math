import Wild.Boundary
import Extension.Statements
import Wild.AllRanks
import Wild.Prescribed
import Example
import Extension
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Check the full transitive dependency sets of all project constants, including private ones. -/
run_cmd do
  let env ← getEnv
  let roots := [`Example, `Wild, `Weights, `Determinant, `SS3, `Apps, `Extension]
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let mut n : Nat := 0
  let mut seen : Nat := 0
  let mut thms : Nat := 0
  for mod in env.header.moduleNames do
    if roots.any (fun root => root.isPrefixOf mod) then
      let some idx := env.getModuleIdx? mod | throwError "missing {mod}"
      let cs := env.header.moduleData[idx.toNat]!.constants
      let t := (cs.filter (fun c => match c with | .thmInfo _ => true | _ => false)).size
      for c in cs do
        let deps ← Lean.collectAxioms c.name
        for a in deps do
          unless allowed.contains a do
            throwError "unexpected dependency {a} in {mod} declaration {c.name}"
      n := n + cs.size
      thms := thms + t
      seen := seen + 1
      logInfo m!"CHECKED {mod} {cs.size} {t}"
  logInfo m!"AXIOM AUDIT FINISHED {seen} modules {n} declarations {thms} theorems"

#print axioms Journal.Weights.schrijverSeymour_matrix_charZero
#print axioms Journal.Weights.schrijverSeymour_matrix_tame_charP
#print axioms Journal.Weights.matrixWeightBound_iff
#print axioms SS3.isGreatest_basisLabelCounts
#print axioms SS3.isLeast_basisLabelCounts
#print axioms SS3.sums_eq_basisSums_copyMat
#print axioms SS3.LinearModel.dual
#print axioms SS3.LinearModel.contract
#print axioms SS3.LinearModel.twoSided
#print axioms SS3.matrix_twoSided
#print axioms SS3.LinearModel.twoSided_tame
#print axioms SS3.tame_connected_blocks
#print axioms SS3.tame_blocks
#print axioms SS3.spread_sigma
#print axioms SS3.differenceGroup_image_eq_basisSums
#print axioms SS3.colourTrimMinor_eq_delete_contract
#print axioms SS3.colourTrimMinor_rank_corank
#print axioms SS3.basisSums_colourTrimMinor_comp
#print axioms SS3.twoSided_gap
#print axioms SS3.twoSided_of_small
#print axioms SS3.exampleCycle_strict_improvement
#print axioms SS3.minCostSums_eq_sum_costLayers
#print axioms SS3.LinearModel.optimum
#print axioms SS3.LinearModel.optimum_target
#print axioms SS3.LinearModel.optimum_avoid
#print axioms SS3.costBlocks_low_layers
#print axioms SS3.exists_minCostSpanningTree_with_sum
#print axioms SS3.ExampleCost.treeSums_eq_univ_via_threshold
#print axioms SS3.LinearModel.robust_of_coatom_deletion_full_rank
#print axioms SS3.LinearModel.robust_of_singleWeight_margin
#print axioms SS3.Robust.succ_le_ncard_hits
#print axioms SS3.Robust.choose_le_ncard_hits_mul
#print axioms SS3.Robust.pack_hits
#print axioms SS3.CutMargin.count
#print axioms SS3.CutMargin.pack
#print axioms SS3.CutMargin.zero_singleton_iff_differenceGroup
#print axioms SS3.exists_independent_representatives
#print axioms SS3.groupedFeasible_image_eq_basisSums
#print axioms SS3.dimensionProfile_bound
#print axioms SS3.profile_full_of_coatoms
#print axioms SS3.det_mul_eq_sum_minors
#print axioms SS3.weightedGram_det_coeff
#print axioms SS3.pencil_support_eq_profileImage
#print axioms SS3.pencil_profileBound
#print axioms SS3.convexCopyMatroid_basisSums
#print axioms SS3.polynomialGroupGrade_support_eq_basisSums
#print axioms SS3.polynomialTwoSided_gap
#print axioms SS3.polynomialTwoSided_of_small
#print axioms SS3.polynomialTwoSided_torsion_free
#print axioms SS3.minkowski_bound
#print axioms SS3.projectionProfile_bound
#print axioms SS3.exists_independent_chords_iff_mem_profileCounts
#print axioms SS3.colourTrimMinor_count_vectors
#print axioms SS3.colourTrimMinor_indep
#print axioms SS3.colourTrimMinor_dual_indep
#print axioms SS3.ExampleTame.internal
#print axioms SS3.ExampleTame.global_failure
#print axioms SS3.ExampleTame.total_aperiodic
#print axioms SS3.ExampleTame.total_size
#print axioms SS3.ExampleTame.pair_sum
#print axioms SS3.Robust.budget_le_corank
#print axioms SS3.ExampleCost.every_target
#print axioms SS3.ExampleCost.costGain_eq_quotient_card_sub_one
#print axioms SS3.CostBlocks.avoid
#print axioms SS3.incidenceMatrix_rank
#print axioms SS3.isMinCostBase_iff_costLayerBases
#print axioms SS3.minCostTreeSums_bound
#print axioms SS3.singleWeight_deletion_losses
#print axioms SS3.exampleCycle_statistics
#print axioms SS3.projectionRankProfile_eq_dimensionProfile
#print axioms SS3.polynomialTwoSided_gap_six
#print axioms SS3.TwoSided.cover
#print axioms SS3.Robust.exponential
#print axioms SS3.LinearModel.exponential
#print axioms SS3.profileBound.missing
#print axioms SS3.dimensionProfile_missing
#print axioms SS3.projections_full
#print axioms SS3.chords_full
#print axioms SS3.profile_polynomial_bound

#print axioms Journal.Weights.schrijverSeymour_matrix_all_fields
#print axioms Wild.detBound
#print axioms Wild.stability
#print axioms Wild.permuted
#print axioms SS3.represented_blocks
#print axioms Journal.Weights.schrijverSeymour_all_fields

#print axioms SS3.offset_mem
#print axioms SS3.small_dims
#print axioms SS3.LinearModel.small_iff
#print axioms SS3.small_support

#print axioms DeterminantExample.four
#print axioms DeterminantExample.detSpace
#print axioms DeterminantExample.visible
#print axioms DeterminantExample.independent_coordinates
#print axioms DeterminantExample.exact_scalar_field

#print axioms Wild.Prescribed.maximum_dimension
#print axioms Wild.Prescribed.maximizer_span

#print axioms Wild.Inseparable.degree
#print axioms Wild.Inseparable.purely
#print axioms Wild.Inseparable.dt_X
#print axioms Wild.Inseparable.constant_iff
#print axioms Wild.Inseparable.line_bound
#print axioms Wild.Inseparable.projection_bound
#print axioms Wild.Inseparable.graph_values
#print axioms Wild.Inseparable.tower_data
#print axioms Wild.Inseparable.det_space_change
#print axioms Wild.Inseparable.two_large
#print axioms Wild.Inseparable.every_basis
#print axioms Wild.Inseparable.all_ranks

#print axioms Paper12.basis_sum_bound
#print axioms Paper12.determinant_bound
#print axioms Paper12.strict_enlargement
#print axioms Wild.Inseparable.second_two
#print axioms Wild.Inseparable.shear_three
