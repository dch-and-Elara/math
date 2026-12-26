import Gaussian.ProjectedSource
import Gaussian.ExcessLaw

namespace Journal.Gaussian

open Threshold MeasureTheory Filter Set
open scoped Topology

variable {d : ℕ} {σ m : ℝ} {e : Signal d}

noncomputable def rareCut (σ m : ℝ) : ℝ :=
  -Real.log (rareSlope σ * m) / rareSlope σ

noncomputable def rareBoundary (σ m R : ℝ) :=
  sourceLevel σ R + rareCut σ m / R

def trigger (e : Signal d) (σ m R : ℝ) :=
  {x | rareBoundary σ m R < projection σ e x}

noncomputable def overshoot (e : Signal d) (σ m R : ℝ) (x : Signal d) :=
  R * (projection σ e x - rareBoundary σ m R)

theorem measurableSet_trigger (e : Signal d) (σ m R : ℝ) : MeasurableSet (trigger e σ m R) :=
  measurableSet_lt measurable_const (by unfold projection; fun_prop)

theorem trigger_integral (hs : 0 < σ) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R)
    (m : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x in trigger e σ m R, g (overshoot e σ m R x) ∂sourceLaw d σ) / sourceMass σ R =
    excessKernel (sourceLevel σ R) R (rareCut σ m) *
      (∫ u in Ioi 0, excessKernel (rareBoundary σ m R) R u * g u) := by
  let A := rareBoundary σ m R
  have h1 := phi_pos A
  have h2 := phi_pos (sourceLevel σ R)
  unfold trigger overshoot
  rw [projected_tail_integral hs he hR _ hg]
  have hmul (u : ℝ) : phi (A + u / R) * g u =
      phi A * (excessKernel A R u * g u) := by
    rw [excessKernel, ← mul_assoc, mul_div_cancel₀ _ h1.ne']
  change ((∫ u in Ioi 0, phi (A + u / R) * g u) / R) / (phi (sourceLevel σ R) / R) =
    phi A / phi (sourceLevel σ R) * (∫ u in Ioi 0, excessKernel A R u * g u)
  simp_rw [hmul]
  rw [integral_const_mul]
  field_simp

theorem boundary_tendsto (σ m : ℝ) :
    Tendsto (fun R => rareBoundary σ m R / R) atTop (𝓝 (rareSlope σ)) := by
  have hz : Tendsto (fun R : ℝ => rareCut σ m / R / R) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := rareCut σ m)).div_atTop tendsto_id).div_atTop tendsto_id
  simpa only [rareBoundary, add_div, add_zero] using (sourceLevel_div_tendsto σ).add hz

theorem trigger_multiplier_tendsto (hs : 1 / 2 < σ) (hm : 0 < m) :
    Tendsto (fun R => excessKernel (sourceLevel σ R) R (rareCut σ m)) atTop
      (𝓝 (rareSlope σ * m)) := by
  have hb := rareSlope_pos hs
  have h := excessKernel_limit (sourceLevel_div_tendsto σ) (rareCut σ m)
  have hz : -rareSlope σ * rareCut σ m = Real.log (rareSlope σ * m) := by
    unfold rareCut
    field_simp
  rwa [hz, Real.exp_log (mul_pos hb hm)] at h

/-- The probability of a projected source event, computed under the original
vector-valued source experiment. -/
theorem trigger_mass_limit (hs : 1 / 2 < σ) (hm : 0 < m) (he : ‖e‖ = 1) :
    Tendsto (fun R => (sourceLaw d σ).real (trigger e σ m R) / sourceMass σ R)
      atTop (𝓝 m) := by
  have hb := rareSlope_pos hs
  have ht := (trigger_multiplier_tendsto hs hm).mul
    (excess_mass_limit hb (boundary_tendsto σ m))
  rw [show rareSlope σ * m * (1 / rareSlope σ) = m by field_simp] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h := trigger_integral (by linarith : 0 < σ) he hR m
    (g := fun _ => (1 : ℝ)) measurable_const
  simpa only [mul_one, setIntegral_const, smul_eq_mul] using h.symm

theorem trigger_excess_limit (hs : 1 / 2 < σ) (hm : 0 < m) (he : ‖e‖ = 1) :
    Tendsto (fun R => (∫ x in trigger e σ m R, overshoot e σ m R x ∂sourceLaw d σ) /
      sourceMass σ R) atTop (𝓝 (m / rareSlope σ)) := by
  have hb := rareSlope_pos hs
  have ht := (trigger_multiplier_tendsto hs hm).mul
    (excess_first_limit hb (boundary_tendsto σ m))
  rw [show rareSlope σ * m * (1 / rareSlope σ) ^ 2 = m / rareSlope σ by field_simp] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (trigger_integral (by linarith : 0 < σ) he hR m (g := id) measurable_id).symm

#print axioms trigger_mass_limit
#print axioms trigger_excess_limit

end Journal.Gaussian

