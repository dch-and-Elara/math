import Complete
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Fail on any nonstandard transitive axiom in a project declaration,
including private helpers and automatically generated declarations. -/
run_cmd do
  let env ← getEnv
  let roots := [`Weights, `Determinant, `Forests, `Blocks, `Design, `Tree, `Ordinary, `LongEars, `ExtendEars, `Complete]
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

#check Journal.Weights.schrijverSeymour_matrix_charZero
#check Journal.Weights.schrijverSeymour_matrix_tame_charP
#print Journal.Weights.matrixWeightBound
#check Journal.Weights.matrixWeightBound_iff
#check Journal.Forests.commonForestCover
#print Journal.Forests.RelabelResult
#check Journal.Forests.commonForestGap
#check Journal.Forests.splitGap_minimum_tendsto

#print axioms Journal.Weights.schrijverSeymour_matrix_charZero
#print axioms Journal.Weights.schrijverSeymour_matrix_tame_charP
#print axioms Journal.Forests.commonForestCover
#print axioms Journal.Forests.commonForestGap
#print axioms Journal.Forests.splitGap_minimum_tendsto

