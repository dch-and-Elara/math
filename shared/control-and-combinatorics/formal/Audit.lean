import Journal
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Fail on any nonstandard transitive axiom in a project declaration,
including private helpers and automatically generated declarations. -/
run_cmd do
  let env ← getEnv
  let roots := [`Achieve, `ActiveBins, `AllPolicies, `Annulus, `AxisCode, `AxisGain, `BinEffort, `BinTail, `Blocks, `CapPacking, `CapsReady, `Cell, `CentralReadout, `CentralReceiver, `ClassicalAchieve, `ClassicalSets, `Clipping, `ClusterTest, `Coarse, `Comparison, `ComparisonBound, `Concentration, `Correction, `CostErrors, `Design, `Determinant, `Ensembles, `ExactSteering, `Exclusion, `ExtendEars, `FineCaps, `FineLoss, `FineTests, `FineWindows, `Forests, `Fractional, `GainExponent, `Gaussian, `GeneralRate, `GeneralSteering, `HigherNS, `InnerCorrection, `KernelBound, `Lenses, `LiftReadout, `LinearControl, `Localization, `LongEars, `ModeCharge, `ModeDirections, `ModeEffort, `ModeGroups, `ModeReplace, `ModeUpper, `NSGain, `NSMiss, `NSTracking, `Ordinary, `OuterReceiver, `OuterSource, `PackedSum, `Partition, `Planar, `PlanarNS, `Posterior, `Profitable, `PureFive, `QuantumBins, `QuantumCaps, `QuantumConclusion, `QuantumCost, `QuantumGeometry, `QuantumOrder, `QuantumScalar, `QuantumTest, `QuantumWindows, `RareReadout, `RateBridge, `Readout, `ReadoutSum, `Receiver, `Replacement, `ResidualBound, `SectorEffort, `SectorGrid, `SeparatedCells, `Separation, `Shorting, `SignalGrid, `SourceBins, `SourceDecay, `SourceUpper, `SteeringGain, `Testing, `ThreePoint, `Threshold, `TotalEffort, `Tree, `TripleSum, `UniformScatter, `Weights, `Window, `WindowProjection, `WindowSeparation, `WindowSum, `Zonal, `Zonal3, `Complete, `Journal]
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
#check Journal.Gaussian.cell_objective_strict
#print Journal.Gaussian.GaussianTrichotomyFixedFiveTarget

