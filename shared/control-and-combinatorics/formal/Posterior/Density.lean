import Gaussian.NoiseLaw
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Journal.Posterior

open Journal.Gaussian MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ}

def variance (p : ℝ) : ℝ := 1 + p ^ 2

theorem variance_pos (p : ℝ) : 0 < variance p := by unfold variance; positivity

def scale (p : ℝ) : ℝ := Real.sqrt (variance p)

theorem scale_pos (p : ℝ) : 0 < scale p := Real.sqrt_pos.mpr (variance_pos p)

def center (p : ℝ) (y : Signal d) : Signal d := (p / variance p) • y

/-- The posterior sender coefficient, including the degenerate zero-source case. -/
def gain (p : ℝ) : ℝ := p ^ 2 / variance p

/-- The Gaussian density of the observation when `p = α * σ`. -/
def observationPDF (p : ℝ) (y : Signal d) : ℝ :=
  Real.exp (-(‖y‖ ^ 2) / (2 * variance p)) / Real.sqrt (2 * Real.pi * variance p) ^ d

theorem observationPDF_pos (p : ℝ) (y : Signal d) : 0 < observationPDF p y :=
  div_pos (Real.exp_pos _) (pow_pos (Real.sqrt_pos.mpr
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (variance_pos p))) _)

def updateSource (σ α : ℝ) (y z : Signal d) : Signal d :=
  σ • ((scale (α * σ))⁻¹ • z + center (α * σ) y)

theorem measurable_updateSource (σ α : ℝ) (y : Signal d) : Measurable (updateSource σ α y) := by
  unfold updateSource
  fun_prop

/-- The exact square completion in standard source coordinates `x = σ • z`. -/
theorem complete_square (p : ℝ) (y z : Signal d) :
    ‖z‖ ^ 2 + ‖y - p • z‖ ^ 2 =
      ‖scale p • (z - center p y)‖ ^ 2 + ‖y‖ ^ 2 / variance p := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, scale, Real.sq_sqrt (variance_pos p).le, center,
    norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm y z]
  unfold variance
  have hq : 1 + p ^ 2 ≠ 0 := (variance_pos p).ne'
  field_simp [hq]
  ring

private def weightConstant (p : ℝ) (y : Signal d) : ℝ :=
  Real.exp (-(‖y‖ ^ 2) / (2 * variance p)) / Real.sqrt (2 * Real.pi) ^ d

private theorem weightConstant_nonneg (p : ℝ) (y : Signal d) : 0 ≤ weightConstant p y := by
  unfold weightConstant
  positivity

theorem weighted_density_eq (p : ℝ) (y z : Signal d) :
    noiseLikelihood z * noiseLikelihood (y - p • z) =
      ENNReal.ofReal (weightConstant p y) * noiseLikelihood (scale p • (z - center p y)) := by
  unfold noiseLikelihood weightConstant
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  have hnum : Real.exp (-(‖z‖ ^ 2) / 2) * Real.exp (-(‖y - p • z‖ ^ 2) / 2) =
      Real.exp (-(‖y‖ ^ 2) / (2 * variance p)) *
        Real.exp (-(‖scale p • (z - center p y)‖ ^ 2) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply congrArg Real.exp
    rw [show -(‖z‖ ^ 2) / 2 + -(‖y - p • z‖ ^ 2) / 2 =
      -(‖z‖ ^ 2 + ‖y - p • z‖ ^ 2) / 2 by ring, complete_square p y z]
    ring
  rw [div_mul_div_comm, div_mul_div_comm, hnum]

private theorem observationPDF_factor (p : ℝ) (y : Signal d) :
    observationPDF p y = weightConstant p y * (scale p ^ d)⁻¹ := by
  unfold observationPDF weightConstant scale
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_pow]
  ring

private theorem lintegral_scale_sub (f : Signal d → ℝ≥0∞) (hf : Measurable f)
    (r : ℝ) (hr : 0 < r) (c : Signal d) :
    (∫⁻ z, f (r • (z - c)) ∂(volume : Measure (Signal d))) =
      ENNReal.ofReal ((r ^ d)⁻¹) * ∫⁻ z, f z ∂(volume : Measure (Signal d)) := by
  calc
    _ = ∫⁻ z, f (r • z) ∂(volume : Measure (Signal d)) :=
      lintegral_sub_right_eq_self (μ := volume) (fun z => f (r • z)) c
    _ = ∫⁻ z, f z ∂(Measure.map (fun z : Signal d => r • z) volume) :=
      (lintegral_map hf (by fun_prop)).symm
    _ = _ := by
      rw [Measure.map_addHaar_smul _ hr.ne', lintegral_smul_measure]
      simp [abs_of_pos hr]

/-- Posterior change of variables for every nonnegative measurable test.
    The normalized source is shifted and rescaled before applying `σ`; no
    inverse of `σ` occurs. -/
theorem posterior_lintegral (σ α : ℝ) (y : Signal d) (f : Signal d → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ x, noiseLikelihood (y - α • x) * f x ∂sourceLaw d σ) =
      ENNReal.ofReal (observationPDF (α * σ) y) *
        ∫⁻ z, f (updateSource σ α y z) ∂sourceLaw d 1 := by
  let p := α * σ
  let r := scale p
  let c := center p y
  let g : Signal d → ℝ≥0∞ := fun z => noiseLikelihood z * f (updateSource σ α y z)
  have hg : Measurable g := (noiseLikelihood_measurable d).mul (hf.comp (measurable_updateSource σ α y))
  have htest : Measurable (fun x => noiseLikelihood (y - α • x) * f x) :=
    ((noiseLikelihood_measurable d).comp (by fun_prop)).mul hf
  have hm : sourceLaw d σ = (sourceLaw d 1).map (fun z => σ • z) := by
    simp [sourceLaw, Measure.map_id']
  have hupdate (z : Signal d) : updateSource σ α y (r • (z - c)) = σ • z := by
    change σ • (r⁻¹ • (r • (z - c)) + c) = _
    rw [smul_smul, inv_mul_cancel₀ (scale_pos p).ne', one_smul, sub_add_cancel]
  calc
    _ = ∫⁻ z, noiseLikelihood (y - p • z) * f (σ • z) ∂sourceLaw d 1 := by
      rw [hm, lintegral_map htest (by fun_prop)]
      simp only [p, smul_smul]
    _ = ∫⁻ z, noiseLikelihood z * (noiseLikelihood (y - p • z) * f (σ • z)) :=
      physical_noise_test (((noiseLikelihood_measurable d).comp (by fun_prop)).mul (hf.comp (by fun_prop)))
    _ = ENNReal.ofReal (weightConstant p y) * ∫⁻ z, g (r • (z - c)) := by
      have hcomp : Measurable (fun z : Signal d => g (r • (z - c))) := hg.comp (by fun_prop)
      rw [← lintegral_const_mul _ hcomp]
      refine lintegral_congr fun z => ?_
      rw [← mul_assoc, weighted_density_eq, mul_assoc]
      simp only [g, hupdate, r, c]
    _ = ENNReal.ofReal (observationPDF p y) * ∫⁻ z, f (updateSource σ α y z) ∂sourceLaw d 1 := by
      rw [lintegral_scale_sub g hg r (scale_pos p) c, ← mul_assoc, ← ENNReal.ofReal_mul (weightConstant_nonneg p y),
        ← observationPDF_factor]
      have hcomp : Measurable (fun z => f (updateSource σ α y z)) :=
        hf.comp (measurable_updateSource σ α y)
      exact congrArg (fun a => ENNReal.ofReal (observationPDF p y) * a) (physical_noise_test hcomp).symm

/-- Normalization of the observation likelihood at a fixed `y`. -/
theorem observation_lintegral (σ α : ℝ) (y : Signal d) :
    (∫⁻ x, noiseLikelihood (y - α • x) ∂sourceLaw d σ) =
      ENNReal.ofReal (observationPDF (α * σ) y) := by
  simpa using posterior_lintegral σ α y (fun _ => 1) measurable_const

/-- The unnormalized posterior measure is exactly a scaled pushforward of the
    standard source. -/
theorem posterior_measure (σ α : ℝ) (y : Signal d) :
    (sourceLaw d σ).withDensity (fun x => noiseLikelihood (y - α • x)) =
      ENNReal.ofReal (observationPDF (α * σ) y) •
        (sourceLaw d 1).map (updateSource σ α y) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hw : Measurable (fun x => noiseLikelihood (y - α • x)) :=
    (noiseLikelihood_measurable d).comp (by fun_prop)
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hf, lintegral_smul_measure,
    lintegral_map hf (measurable_updateSource σ α y), smul_eq_mul]
  exact posterior_lintegral σ α y f hf

end
end Journal.Posterior

#print axioms Journal.Posterior.complete_square
#print axioms Journal.Posterior.observation_lintegral
#print axioms Journal.Posterior.posterior_measure
