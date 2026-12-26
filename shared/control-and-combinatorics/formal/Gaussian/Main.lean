import QuantumCost.Assembly
import QuantumCost.Readout
import QuantumConclusion.Targets

namespace Journal.Gaussian
open Filter
open scoped Topology

theorem exact_quantum_converse : Journal.QuantumConclusion.QuantumBound :=
  Journal.QuantumCost.quantum_bound Journal.QuantumCost.paid_readout

theorem quantumGainUpper (k : ℕ) {σ : ℝ} (hσ : 1/2 < σ) :
    ∃ p : Lenses.General.StrictCapData k (Real.arcsin (1 / signalRadius σ)),
      GainUpper cheapLimit (relativeGain (k + 3) σ (quantumValue (k + 3) σ)) (capRatio p) :=
  Journal.QuantumConclusion.quantumGainUpper exact_quantum_converse k hσ

theorem planarQuantumFirstGain (σ : ℝ) (hσ : 1 / 2 < σ) :
    Tendsto (relativeGain 2 σ (quantumValue 2 σ)) cheapLimit
      (𝓝 (sphericalCodeNumber 2 (signalRadius σ) : ℝ)) :=
  Journal.QuantumConclusion.planarQuantumFirstGain exact_quantum_converse hσ

theorem gaussianTrichotomyFixedFive : GaussianTrichotomyFixedFiveTarget :=
  Journal.QuantumConclusion.gaussianTrichotomyFixedFive exact_quantum_converse

theorem gaussianTrichotomy : GaussianTrichotomyTarget :=
  Journal.QuantumConclusion.gaussianTrichotomy exact_quantum_converse

#print axioms exact_quantum_converse
#print axioms quantumGainUpper
#print axioms planarQuantumFirstGain
#print axioms gaussianTrichotomyFixedFive
#print axioms gaussianTrichotomy
end Journal.Gaussian

