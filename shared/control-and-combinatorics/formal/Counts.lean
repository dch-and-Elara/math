import Journal
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Count all stored project declarations and the subset tagged as theorems. -/
run_cmd do
  let env ← getEnv
  let roots := [`Achieve, `ActiveBins, `AllPolicies, `Annulus, `AxisCode, `AxisGain, `BinEffort, `BinTail, `Blocks, `CapPacking, `CapsReady, `Cell, `CentralReadout, `CentralReceiver, `ClassicalAchieve, `ClassicalSets, `Clipping, `ClusterTest, `Coarse, `Comparison, `ComparisonBound, `Concentration, `Correction, `CostErrors, `Design, `Determinant, `Ensembles, `ExactSteering, `Exclusion, `ExtendEars, `FineCaps, `FineLoss, `FineTests, `FineWindows, `Forests, `Fractional, `GainExponent, `Gaussian, `GeneralRate, `GeneralSteering, `HigherNS, `InnerCorrection, `KernelBound, `Lenses, `LiftReadout, `LinearControl, `Localization, `LongEars, `ModeCharge, `ModeDirections, `ModeEffort, `ModeGroups, `ModeReplace, `ModeUpper, `NSGain, `NSMiss, `NSTracking, `Ordinary, `OuterReceiver, `OuterSource, `PackedSum, `Partition, `Planar, `PlanarNS, `Posterior, `Profitable, `PureFive, `QuantumBins, `QuantumCaps, `QuantumConclusion, `QuantumCost, `QuantumGeometry, `QuantumOrder, `QuantumScalar, `QuantumTest, `QuantumWindows, `RareReadout, `RateBridge, `Readout, `ReadoutSum, `Receiver, `Replacement, `ResidualBound, `SectorEffort, `SectorGrid, `SeparatedCells, `Separation, `Shorting, `SignalGrid, `SourceBins, `SourceDecay, `SourceUpper, `SteeringGain, `Testing, `ThreePoint, `Threshold, `TotalEffort, `Tree, `TripleSum, `UniformScatter, `Weights, `Window, `WindowProjection, `WindowSeparation, `WindowSum, `Zonal, `Zonal3, `Complete, `Journal]
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut mods : Nat := 0
  for mod in env.header.moduleNames do
    if roots.any (fun root => root.isPrefixOf mod) then
      let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
      let cs := env.header.moduleData[idx.toNat]!.constants
      let t := cs.filter (fun c => match c with | .thmInfo _ => true | _ => false)
      mods := mods + 1
      total := total + cs.size
      thms := thms + t.size
      logInfo m!"MODULE {mod} {cs.size} {t.size}"
  logInfo m!"TOTAL {mods} modules {total} declarations {thms} theorems"
