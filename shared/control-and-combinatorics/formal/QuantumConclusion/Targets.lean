import QuantumConclusion.Limit
import ExactSteering.Higher
import ExactSteering.Planar
import Gaussian.StrictAdvantage

namespace Journal.QuantumConclusion

open Gaussian ExactSteering Filter
open scoped Topology

/-- In physical dimension k+3 the upper coefficient uses the same cap data
as the nonsignaling lower estimate. -/
theorem quantumGainUpper (quantum_bound : QuantumBound) (k : ℕ) {σ : ℝ}
    (hσ : 1 / 2 < σ) :
    ∃ p : Lenses.General.StrictCapData k (Real.arcsin (1 / signalRadius σ)),
      GainUpper cheapLimit (relativeGain (k + 3) σ (quantumValue (k + 3) σ)) (capRatio p) := by
  obtain ⟨p, D, hD, hmargin, hExact⟩ := higher_exactBound_same_dimension.{0, 0} k hσ
  exact ⟨p, quantum_bound (k + 3) σ hσ D hD hmargin (capRatio p) hExact⟩

/-- In two dimensions the classical code is also an exact first-gain
coefficient for the quantum infimum. -/
theorem planarQuantumFirstGain (quantum_bound : QuantumBound) {σ : ℝ}
    (hσ : 1 / 2 < σ) :
    Tendsto (relativeGain 2 σ (quantumValue 2 σ)) cheapLimit
      (𝓝 (sphericalCodeNumber 2 (signalRadius σ) : ℝ)) := by
  have ha : 1 < signalRadius σ := by linarith [signalRadius_gt_two hσ]
  obtain ⟨D, hD, hmargin, hExact⟩ := planar_exactBound ha
  exact (planarQuantumFirstGain_iff_upper hσ).mpr
    (quantum_bound 2 σ hσ D hD hmargin (sphericalCodeNumber 2 (signalRadius σ) : ℝ) hExact)

/-- The strict cost inequalities with a single full-rank density matrix
of size five for the quantum witness. -/
theorem gaussianTrichotomyFixedFive (quantum_bound : QuantumBound) :
    GaussianTrichotomyFixedFiveTarget :=
  fixedFive_of_quantum_upper (fun σ hσ => quantumGainUpper quantum_bound 1 (σ := σ) hσ)

/-- The strict cost inequalities for the actual three policy infima. -/
theorem gaussianTrichotomy (quantum_bound : QuantumBound) : GaussianTrichotomyTarget :=
  fixedFive_implies_strict (gaussianTrichotomyFixedFive quantum_bound)

end Journal.QuantumConclusion
