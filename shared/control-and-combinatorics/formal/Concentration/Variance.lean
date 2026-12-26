import ClassicalAchieve.Tracking
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

namespace Journal.Concentration

open Gaussian MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

noncomputable section

variable {d : ℕ}

/-- Barycenter of a finite signal measure, with value zero for the zero measure. -/
def mean (μ : Measure (Signal d)) : Signal d := (μ.real univ)⁻¹ • ∫ u, u ∂μ

/-- The variance includes the total mass of the component. -/
def scatter (μ : Measure (Signal d)) : ℝ := ∫ u, ‖u - mean μ‖ ^ 2 ∂μ

theorem scatter_nonneg (μ : Measure (Signal d)) : 0 ≤ scatter μ :=
  integral_nonneg fun _ => sq_nonneg _

private theorem integrable_sqDist (μ : Measure (Signal d)) [IsFiniteMeasure μ]
    {c : Signal d} {r : ℝ} (hμ : ∀ᵐ u ∂μ, u ∈ closedBall c r) (a : Signal d) :
    Integrable (fun u => ‖u - a‖ ^ 2) μ := by
  apply Integrable.of_bound (by fun_prop) ((|r| + ‖c - a‖) ^ 2)
  filter_upwards [hμ] with u hu
  have huc : ‖u - c‖ ≤ |r| := (by simpa only [mem_closedBall, dist_eq_norm] using hu :
    ‖u - c‖ ≤ r).trans (le_abs_self r)
  have htri : ‖u - a‖ ≤ |r| + ‖c - a‖ := by
    rw [← sub_add_sub_cancel u c a]
    exact (norm_add_le _ _).trans (add_le_add huc le_rfl)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri

/-- The barycenter minimizes the integrated squared distance. -/
theorem scatter_le_integral_sqDist (μ : Measure (Signal d)) [IsFiniteMeasure μ]
    {c : Signal d} {r : ℝ} (hμ : ∀ᵐ u ∂μ, u ∈ closedBall c r) (a : Signal d) :
    scatter μ ≤ ∫ u, ‖u - a‖ ^ 2 ∂μ := by
  by_cases hm : μ.real univ = 0
  · have hzero : μ = 0 := Measure.measure_univ_eq_zero.mp
      ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp hm)
    simp [hzero, scatter]
  have hid : Integrable (fun u : Signal d => u) μ := by
    apply Integrable.of_bound (by fun_prop) (r + ‖c‖)
    filter_upwards [hμ] with u hu
    have huc : ‖u - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hu
    calc
      ‖u‖ = ‖(u - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ r + ‖c‖ := add_le_add huc le_rfl
  have hcenter : (∫ u, u - mean μ ∂μ) = 0 := by
    rw [integral_sub hid (integrable_const _), integral_const, mean, smul_smul,
      mul_inv_cancel₀ hm, one_smul, sub_self]
  let b := mean μ - a
  have he (u : Signal d) : ‖u - a‖ ^ 2 =
      ‖u - mean μ‖ ^ 2 + 2 * ⟪b, u - mean μ⟫ + ‖b‖ ^ 2 := by
    rw [← sub_add_sub_cancel u (mean μ) a, norm_add_sq_real, real_inner_comm]
  have hi : Integrable (fun u => u - mean μ) μ := hid.sub (integrable_const _)
  have hvar := integrable_sqDist μ hμ (mean μ)
  have hcross : Integrable (fun u => 2 * ⟪b, u - mean μ⟫) μ := (hi.const_inner b).const_mul 2
  have hsum : Integrable (fun u => ‖u - mean μ‖ ^ 2 + 2 * ⟪b, u - mean μ⟫) μ :=
    hvar.add hcross
  simp_rw [he]
  rw [integral_add hsum (integrable_const (‖b‖ ^ 2)), integral_add hvar hcross,
    integral_const_mul, integral_inner hi, hcenter,
    inner_zero_right, mul_zero, add_zero, integral_const, smul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg _))

/-- The physical tracking risk of a finite signal measure and a decoder. -/
def trackingRisk (μ : Measure (Signal d)) (g : Signal d → Signal d) : ℝ≥0∞ :=
  ∫⁻ y, ∫⁻ u, ClassicalAchieve.atom y u (g y) ∂μ ∂volume

/-- A dimension-only constant from the volume of a unit observation ball. -/
def ballConstant (d : ℕ) : ℝ :=
  (volume : Measure (Signal d)).real (ball 0 1) / Real.sqrt (2 * Real.pi) ^ d

theorem ballConstant_pos (d : ℕ) : 0 < ballConstant d := by
  unfold ballConstant
  have hv : 0 < (volume : Measure (Signal d)).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_ne_top
  exact div_pos hv (pow_pos (Real.sqrt_pos.mpr (by positivity)) _)

private theorem likelihood_floor {c y u : Signal d} {r : ℝ}
    (hy : y ∈ ball c 1) (hu : u ∈ closedBall c r) :
    ENNReal.ofReal (Real.exp (-(r + 1) ^ 2 / 2) / Real.sqrt (2 * Real.pi) ^ d) ≤
      noiseLikelihood (y - u) := by
  have ht : ‖y - u‖ ≤ r + 1 := by
    rw [← dist_eq_norm]
    have hy' : dist y c < 1 := hy
    have hu' : dist c u ≤ r := by rw [dist_comm]; exact hu
    linarith [dist_triangle y c u]
  have hs := (sq_le_sq₀ (norm_nonneg (y - u)) ((norm_nonneg _).trans ht)).mpr ht
  unfold noiseLikelihood
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith)) (by positivity))

/-- Restrict observations to the unit ball at the component center and use
the same Gaussian likelihood floor for all signals in the component. -/
theorem scatter_le_trackingRisk (μ : Measure (Signal d)) [IsFiniteMeasure μ]
    (g : Signal d → Signal d) {c : Signal d} {r : ℝ}
    (hμ : ∀ᵐ u ∂μ, u ∈ closedBall c r) :
    ENNReal.ofReal (ballConstant d * Real.exp (-(r + 1) ^ 2 / 2) * scatter μ) ≤
      trackingRisk μ g := by
  let L := Real.exp (-(r + 1) ^ 2 / 2) / Real.sqrt (2 * Real.pi) ^ d
  have hL : 0 ≤ L := by unfold L; positivity
  have hvol : (volume : Measure (Signal d)) (ball c 1) = volume (ball 0 1 : Set (Signal d)) := by
    exact Measure.addHaar_ball_center volume c 1
  have hconst : ENNReal.ofReal (ballConstant d * Real.exp (-(r + 1) ^ 2 / 2) * scatter μ) =
      (ENNReal.ofReal L * ENNReal.ofReal (scatter μ)) * volume (ball c 1) := by
    rw [hvol, ← ENNReal.ofReal_toReal (measure_ball_ne_top (μ := (volume : Measure (Signal d)))
      (x := 0) (r := 1)), ← ENNReal.ofReal_mul hL,
      ← ENNReal.ofReal_mul (mul_nonneg hL (scatter_nonneg μ))]
    congr 1
    change _ = L * scatter μ * (volume : Measure (Signal d)).real (ball 0 1)
    unfold ballConstant L
    ring
  rw [hconst, ← Measure.restrict_apply_univ, ← lintegral_const]
  refine (lintegral_mono_ae (μ := volume.restrict (ball c 1)) ?_).trans
    (setLIntegral_le_lintegral (ball c 1) _)
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  calc
    _ ≤ ENNReal.ofReal L * ENNReal.ofReal (∫ u, ‖u - g y‖ ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (scatter_le_integral_sqDist μ hμ (g y))) zero_le
    _ = ∫⁻ u, ENNReal.ofReal L * ENNReal.ofReal (‖u - g y‖ ^ 2) ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_sqDist μ hμ _)
        (ae_of_all _ fun _ => sq_nonneg _), lintegral_const_mul _ (by fun_prop)]
    _ ≤ ∫⁻ u, ClassicalAchieve.atom y u (g y) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hμ] with u hu
      exact mul_le_mul_of_nonneg_right (likelihood_floor hy hu) zero_le

/-- Signals strictly farther from the component barycenter than the cutoff. -/
def far (μ : Measure (Signal d)) (a : ℝ) : Set (Signal d) :=
  {u | a < ‖u - mean μ‖}

theorem far_measurable (μ : Measure (Signal d)) (a : ℝ) : MeasurableSet (far μ a) :=
  measurableSet_lt measurable_const (by fun_prop)

/-- Chebyshev's bound in the same units as the signal measure. -/
theorem far_mass_mul_le_scatter (μ : Measure (Signal d)) [IsFiniteMeasure μ]
    {c : Signal d} {r : ℝ} (hμ : ∀ᵐ u ∂μ, u ∈ closedBall c r) {a : ℝ} (ha : 0 ≤ a) :
    a ^ 2 * μ.real (far μ a) ≤ scatter μ := by
  have hm : Measurable (fun u => ENNReal.ofReal (‖u - mean μ‖ ^ 2)) := by fun_prop
  have h := mul_meas_ge_le_lintegral (μ := μ) hm (ENNReal.ofReal (a ^ 2))
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sqDist μ hμ _)
    (ae_of_all _ fun _ => sq_nonneg _)] at h
  have hs : far μ a ⊆ {u | ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (‖u - mean μ‖ ^ 2)} :=
    fun u hu => ENNReal.ofReal_le_ofReal ((sq_le_sq₀ ha (norm_nonneg _)).mpr (le_of_lt hu))
  have hw := (mul_le_mul_of_nonneg_left (measure_mono (μ := μ) hs) zero_le).trans h
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (far μ a)), ← ENNReal.ofReal_mul (sq_nonneg _)] at hw
  exact (ENNReal.ofReal_le_ofReal_iff (scatter_nonneg μ)).mp hw

theorem far_mass_le_trackingRisk (μ : Measure (Signal d)) [IsFiniteMeasure μ]
    (g : Signal d → Signal d) {c : Signal d} {r : ℝ}
    (hμ : ∀ᵐ u ∂μ, u ∈ closedBall c r) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (ballConstant d * Real.exp (-(r + 1) ^ 2 / 2) * a ^ 2 *
      μ.real (far μ a)) ≤ trackingRisk μ g := by
  rw [mul_assoc (ballConstant d * _)]
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (far_mass_mul_le_scatter μ hμ ha)
    (mul_nonneg (ballConstant_pos d).le (Real.exp_pos _).le))).trans
    (scatter_le_trackingRisk μ g hμ)

end

end Journal.Concentration
