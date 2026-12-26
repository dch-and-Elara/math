
import Gaussian.AffineBaseline
import Gaussian.CodeCardinality
import Gaussian.CrossoverIntegral

namespace Journal.Gaussian

open Filter Set
open scoped Topology

noncomputable def gaussianScalarGain (σ m z : ℝ) : ℝ :=
  scalarModeGain (signalRadius σ) (rareSlope σ) (effortCoefficient σ) (crossoverPower σ)
    (crossoverConstant σ) m z

/-- The manuscript's Ψ*, the supremum of the actual Gaussian scalar objective. -/
noncomputable def gaussianScalarMaximum (σ : ℝ) : ℝ :=
  sSup {g : ℝ | ∃ m > 0, ∃ z, gaussianScalarGain σ m z = g}

theorem gaussianScalarMaximum_spec {σ : ℝ} (hσ : 1 / 2 < σ) :
    0 < gaussianScalarMaximum σ ∧
    ∃ m > 0, ∃ z, gaussianScalarGain σ m z = gaussianScalarMaximum σ := by
  let a := signalRadius σ
  let C := effortCoefficient σ
  let θ := crossoverPower σ
  have ha := signalRadius_gt_two hσ
  have hapos : 0 < a := lt_trans (by norm_num) ha
  have hC : C * (a - 2) = 1 := effort_radius_identity hσ
  have hθa : θ * a = a - 1 := crossover_power_identity hσ
  have hθ : 0 < θ := by
    change 0 < (a - 1) / a
    exact div_pos (by linarith) hapos
  have hθ1 : θ < 1 := by
    change (a - 1) / a < 1
    exact (div_lt_iff₀ hapos).mpr (by linarith)
  have he : (θ * C - (1 - θ)) * (a - 2) = 1 - θ := by
    nlinarith only [congrArg (fun x : ℝ => θ * x) hC, hθa]
  have hepos : 0 < θ * C - (1 - θ) := by
    by_contra! hn
    have hd : 0 ≤ a - 2 := sub_nonneg.mpr ha.le
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hd]
  have hescape : 0 < C + (θ - 1) / θ := by
    by_contra! hn
    have hbad := mul_nonpos_of_nonpos_of_nonneg hn hθ.le
    rw [add_mul, div_mul_cancel₀ _ hθ.ne'] at hbad
    nlinarith only [hbad, hepos]
  obtain ⟨m, hm, z, hpos, hmax⟩ :=
    scalarModeGain_exists_positive_maximum hapos (rareSlope_pos hσ) hθ
      (crossoverConstant_pos hσ) hescape
  let values : Set ℝ := {g : ℝ | ∃ m > 0, ∃ z, gaussianScalarGain σ m z = g}
  have hv : gaussianScalarGain σ m z ∈ values := ⟨m, hm, z, rfl⟩
  have hub : ∀ g ∈ values, g ≤ gaussianScalarGain σ m z := by
    rintro _ ⟨m', hm', z', rfl⟩
    exact hmax m' hm' z'
  have hs : gaussianScalarMaximum σ = gaussianScalarGain σ m z := by
    change sSup values = _
    exact le_antisymm (csSup_le ⟨_, hv⟩ hub) (le_csSup ⟨_, hub⟩ hv)
  exact ⟨hs.symm ▸ hpos, m, hm, z, hs.symm⟩

/-- Target of the main asymptotic in r2 Theorem A at fixed dimension and source
variance. This proposition records the remaining model-level proof obligation;
the affine and deterministic values are the actual quadratic-cost infima. -/
def ClassicalFirstGainTarget (d : ℕ) (σ : ℝ) : Prop :=
  Tendsto
    (normalizedGain (fun t => (affineValue d σ t).toReal)
      (fun t => (deterministicValue d σ t).toReal)
      (firstGainScale (gaussianScalarMaximum σ) σ))
    cheapLimit (𝓝 (sphericalCodeNumber d (signalRadius σ) : ℝ))

#print axioms gaussianScalarMaximum_spec
#print axioms ClassicalFirstGainTarget

end Journal.Gaussian
