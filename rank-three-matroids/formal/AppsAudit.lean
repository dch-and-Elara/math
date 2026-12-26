import Apps
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Fail on any nonstandard transitive axiom in a project declaration,
including private helpers and automatically generated declarations. -/
run_cmd do
  let env ← getEnv
  let roots := [`Weights, `Determinant, `SS3, `Apps]
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let mut n : Nat := 0
  let mut seen : Nat := 0
  for mod in env.header.moduleNames do
    if roots.any (fun root => root.isPrefixOf mod) then
      let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
      let cs := env.header.moduleData[idx.toNat]!.constants
      for c in cs do
        let deps ← Lean.collectAxioms c.name
        for a in deps do
          unless allowed.contains a do
            throwError "Unexpected axiom {a} in {mod} declaration {c.name}"
        n := n + 1
      seen := seen + 1
      logInfo m!"CHECKED {mod} {cs.size}"
  logInfo m!"AXIOM AUDIT FINISHED {seen} modules {n} declarations"

#print SS3.sums
#print SS3.Bound
#print SS3.basisSums
#print Journal.Weights.periods
#check SS3.schrijverSeymour_rank_le_three
#check SS3.list_weight_bound
#check SS3.singleton_weight_bound
#print axioms SS3.no_bad
#print axioms SS3.schrijverSeymour_rank_le_three
#print axioms SS3.list_weight_bound
#print axioms SS3.singleton_weight_bound
#print axioms SS3.rank_three_abelian
#print axioms SS3.symmetric_singleton_bound
#print axioms SS3.StableFamily.sigma
#print axioms SS3.StableFamily.represented
#print axioms SS3.StableFamily.corank_six
#print axioms SS3.bound_sigma_rank_three
#print axioms SS3.obstruction_of_failure
#print axioms SS3.bound_of_weakSidon
#print axioms SS3.bound_of_proper_quotient_subgroups_cyclic_prime_power
#print axioms SS3.bound_of_period_quotient_card_lt_minFac_cube
#print axioms SS3.minFac_bound
#print axioms SS3.torsion_gap_quotient
#print axioms SS3.torsion_gap
#print axioms SS3.bound_torsion_free
#print axioms SS3.seven_value_bound
#print axioms SS3.singleton_bound_torsion_corank
#print axioms SS3.singleton_failure_eleven
#print axioms SS3.singleton_failure_seventeen
#print axioms SS3.singleton_failure_odd_seventeen
#print axioms SS3.forbidden_sums_ncard_of_forall
#print axioms SS3.outside_six
#print axioms SS3.outside_weakSidon
#print axioms SS3.many_outside_small
#print axioms SS3.sums_eq_univ_of_forall_proper
#print axioms SS3.QuotientCoverage.project
#print axioms SS3.sums_eq_univ_of_removal_rank_le_three
#print axioms SS3.pack_target_sums_rank_le_three
#print axioms SS3.pack_target_bases_rank_le_three
#print axioms SS3.many_outside
#print axioms SS3.WeakSidon.quotient
#print axioms SS3.bound_excess_six
#print axioms SS3.TwoCosets.strict_size
#print axioms SS3.bound_of_torsion_image
#print axioms SS3.bound_of_torsion_excess
