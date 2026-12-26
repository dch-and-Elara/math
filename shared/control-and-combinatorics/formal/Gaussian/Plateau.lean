import Gaussian.Trigger

namespace Journal.Gaussian
open Threshold MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace Topology

variable {d : ℕ} {σ m : ℝ} {e : Signal d}

/-- Exact improvement in effort relative to sending zero on one directional tail. -/
noncomputable def plateauPotential (σ m z R : ℝ) (e : Signal d) :=
  (∫ x in trigger e σ m R, ‖x‖ ^ 2 - ‖height σ R z • e - x‖ ^ 2 ∂sourceLaw d σ) /
    sourceMass σ R

theorem plateauPotential_eq (hs : 0 < σ) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (m z : ℝ) :
    plateauPotential σ m z R e = (height σ R z / R) *
      (2 * σ * ((∫ x in trigger e σ m R, overshoot e σ m R x ∂sourceLaw d σ) / sourceMass σ R)
      + (2 * σ * rareCut σ m - z) * ((sourceLaw d σ).real (trigger e σ m R) / sourceMass σ R)) := by
  have hi : Integrable (projection σ e) (sourceLaw d σ) :=
    (unit_projection_law hs he).integrable_comp_of_integrable IsGaussian.integrable_id
  have ho : Integrable (overshoot e σ m R) (sourceLaw d σ) :=
    (hi.sub (integrable_const _)).const_mul _
  have hx (x : Signal d) :
      ‖x‖ ^ 2 - ‖height σ R z • e - x‖ ^ 2 =
      height σ R z / R * (2 * σ * overshoot e σ m R x + (2 * σ * rareCut σ m - z)) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs, real_inner_smul_left]
    unfold height overshoot rareBoundary projection
    field_simp
    ring
  unfold plateauPotential
  simp_rw [hx]
  rw [integral_const_mul, integral_add (ho.restrict.const_mul _) (integrable_const _),
    integral_const_mul, setIntegral_const, smul_eq_mul]
  ring

theorem plateau_height_limit (σ z : ℝ) :
    Tendsto (fun R => height σ R z / R) atTop (𝓝 (signalRadius σ)) := by
  have hz : Tendsto (fun R : ℝ => z / R / R) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := z)).div_atTop tendsto_id).div_atTop tendsto_id
  have hh := ((sourceLevel_div_tendsto σ).const_mul (2 * σ)).add hz
  rw [sourceSlope_height, add_zero] at hh
  simpa only [height, add_div, mul_div_assoc] using hh

theorem plateauPotential_limit (hs : 1/2 < σ) (hm : 0 < m) (he : ‖e‖ = 1) (z : ℝ) :
    Tendsto (fun R => plateauPotential σ m z R e) atTop
      (𝓝 (signalRadius σ * m * (effortCoefficient σ * (1 - Real.log (rareSlope σ * m)) - z))) := by
  have hb := rareSlope_pos hs
  have h := (plateau_height_limit σ z).mul
    (((trigger_excess_limit hs hm he).const_mul (2 * σ)).add
    ((trigger_mass_limit hs hm he).const_mul (2 * σ * rareCut σ m - z)))
  have heq : signalRadius σ * (2 * σ * (m / rareSlope σ) + (2 * σ * rareCut σ m - z) * m) =
      signalRadius σ * m * (effortCoefficient σ * (1 - Real.log (rareSlope σ * m)) - z) := by
    unfold effortCoefficient rareCut
    field_simp
    ring
  rw [heq] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (plateauPotential_eq (by linarith) he hR m z).symm

theorem plateauPotential_cheapLimit (hs : 1/2 < σ) (hm : 0 < m) (he : ‖e‖ = 1) (z : ℝ) :
    Tendsto (fun t => plateauPotential σ m z (observationScale t) e) cheapLimit
      (𝓝 (signalRadius σ * m * (effortCoefficient σ * (1 - Real.log (rareSlope σ * m)) - z))) :=
  (plateauPotential_limit hs hm he z).comp observationScale_tendsto

#print axioms plateauPotential_cheapLimit
end Journal.Gaussian

