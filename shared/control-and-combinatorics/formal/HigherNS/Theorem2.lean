import Gaussian.Main
import Gaussian.PhysicalLower

namespace Journal.HigherNS

open Journal.Gaussian Journal.CapPacking Filter
open scoped ENNReal Topology

/-- The higher-dimensional quantum and nonsignaling comparison in Theorem 2,
including strict separation of the physical costs at small tariffs. -/
theorem theorem2_higher_nonsignaling (k : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ p : Lenses.General.StrictCapData k (Real.arcsin (1 / signalRadius σ)),
      GainUpper cheapLimit (relativeGain (k + 3) σ (quantumValue (k + 3) σ)) (capRatio p) ∧
      capRatio p < 1 / f_d (k + 3) (by omega) (signalRadius σ) ∧
      GainLower cheapLimit (relativeGain (k + 3) σ (nonsignalingValue (k + 3) σ))
        (1 / f_d (k + 3) (by omega) (signalRadius σ)) ∧
      ∀ᶠ t in cheapLimit, nonsignalingValue (k + 3) σ t < quantumValue (k + 3) σ t := by
  obtain ⟨p, hq⟩ := quantumGainUpper k hσ
  have hgap := (nonsignaling_above_ratio k hσ p).1
  have hns := nonsignalingGainLower (k + 3) (by omega) hσ
  have hscale := firstGainScale_eventually_pos (σ := σ) (gaussianScalarMaximum_spec hσ).1
  have hcost : ∀ᶠ t in cheapLimit,
      (nonsignalingValue (k + 3) σ t).toReal < (quantumValue (k + 3) σ t).toReal :=
    eventually_cost_lt_of_gain_gap (affine := fun t => (affineValue (k + 3) σ t).toReal)
      hscale hns hq hgap
  refine ⟨p, hq, hgap, hns, ?_⟩
  filter_upwards [hcost] with t ht
  by_contra! h
  exact ht.not_ge (ENNReal.toReal_mono (nonsignalingValue_lt_top (k + 3) σ t).ne h)

#print axioms theorem2_higher_nonsignaling

end Journal.HigherNS
