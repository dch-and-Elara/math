import SourceBins.Asymptotic
import Testing.Bins

namespace Journal.SourceBins

open Journal.Gaussian Journal.Testing Journal.Shorting MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Topology

variable {d n : ℕ}

/-- The source input to the conditional state is a full projection bin.
Its normalizing probability is independent of the measurable sender cell `S`. -/
theorem conditionalBinState_sourceBin (p : FiniteQuantumMeasurements d n)
    (σ : ℝ) (e : Signal d) (L w threshold : ℝ) {S : Set (Signal d)} (hS : MeasurableSet S)
    {i : BinIndex L w} (hthreshold : 0 < threshold)
    (hi : i ∈ keptIndices (sourceLaw d σ) e L w threshold) :
    let ν := sourceLaw d σ
    let T := sourceBin e L w i
    0 < ν.real T ∧ (conditionalBinState p ν S T).PosSemidef ∧
      conditionalBinState p ν S T ≼ p.rho ∧
      ν.real T • conditionalBinState p ν S T = binState p ν S T := by
  have hp := keptIndices_mass_pos hthreshold hi
  exact ⟨hp, conditionalBinState_posSemidef p (sourceLaw d σ) (sourceBin e L w i) hS,
    conditionalBinState_le_rho p (sourceLaw d σ) hS hp, prob_smul_conditionalBinState p (sourceLaw d σ) hp⟩

theorem eventually_conditionalBinState_sourceBin (d n : ℕ) (σ C ζ κ : ℝ) :
    ∀ᶠ t in cheapLimit, ∀ (e : Signal d) (p : FiniteQuantumMeasurements d n)
      {S : Set (Signal d)}, MeasurableSet S →
      let ν := sourceLaw d σ
      let L := C * observationScale t
      let w := t ^ ζ
      ∀ i ∈ keptIndices ν e L w (discardThreshold σ t κ),
        let T := sourceBin e L w i
        0 < ν.real T ∧ (conditionalBinState p ν S T).PosSemidef ∧
          conditionalBinState p ν S T ≼ p.rho ∧
          ν.real T • conditionalBinState p ν S T = binState p ν S T := by
  filter_upwards [eventually_discardThreshold_pos σ κ] with t hp
  intro e p S hS
  dsimp only
  intro i hi
  exact conditionalBinState_sourceBin p σ e _ _ _ hS hp hi

#print axioms conditionalBinState_sourceBin
#print axioms eventually_conditionalBinState_sourceBin

end Journal.SourceBins
