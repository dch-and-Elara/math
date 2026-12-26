import Posterior.Density
import Mathlib.Probability.Distributions.Gaussian.Fernique

namespace Journal.Posterior

open Journal.Gaussian MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ}

theorem sourceLaw_one_eq_std (d : ℕ) : sourceLaw d 1 = stdGaussian (Signal d) := by
  simp [sourceLaw, Measure.map_id']

/-- The conditional affine action in standard Gaussian posterior coordinates. -/
theorem action_updateSource (σ α : ℝ) (y z : Signal d) :
    α • updateSource σ α y z = ((α * σ) / scale (α * σ)) • z + gain (α * σ) • y := by
  unfold updateSource center gain
  simp only [smul_smul, smul_add, div_eq_mul_inv, pow_two, mul_assoc]

/-- Change of variables for real or vector Bochner integrals against the
    unnormalized posterior. -/
theorem posterior_integral_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (σ α : ℝ) (y : Signal d) {f : Signal d → F} (hf : Measurable f) :
    (∫ x, (noiseLikelihood (y - α • x)).toReal • f x ∂sourceLaw d σ) =
      observationPDF (α * σ) y • ∫ z, f (updateSource σ α y z) ∂stdGaussian (Signal d) := by
  have hw : Measurable (fun x => noiseLikelihood (y - α • x)) :=
    (noiseLikelihood_measurable d).comp (by fun_prop)
  rw [← integral_withDensity_eq_integral_toReal_smul hw
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f, posterior_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (observationPDF_pos _ _).le, sourceLaw_one_eq_std,
    integral_map (measurable_updateSource σ α y).aemeasurable hf.aestronglyMeasurable]

theorem observation_integral (σ α : ℝ) (y : Signal d) :
    (∫ x, (noiseLikelihood (y - α • x)).toReal ∂sourceLaw d σ) = observationPDF (α * σ) y := by
  simpa using posterior_integral_smul (F := ℝ) σ α y (f := fun _ => 1) measurable_const

theorem stdGaussian_affine_sq_integrable (k : ℝ) (w : Signal d) :
    Integrable (fun z : Signal d => ‖k • z + w‖ ^ 2) (stdGaussian (Signal d)) := by
  have h : MemLp (fun z : Signal d => k • z + w) 2 (stdGaussian (Signal d)) :=
    (IsGaussian.memLp_two_id.const_smul k).add (memLp_const w)
  exact h.integrable_norm_pow (by decide)

private theorem stdGaussian_inner_integrable (k : ℝ) (w : Signal d) :
    Integrable (fun z : Signal d => ⟪k • z, w⟫_ℝ) (stdGaussian (Signal d)) := by
  have h : Integrable (fun z : Signal d => k • z) (stdGaussian (Signal d)) :=
    IsGaussian.integrable_fun_id.smul k
  have h' := (innerSL ℝ w).integrable_comp h
  simpa only [Function.comp_apply, coe_innerSL_apply, real_inner_comm w] using h'

/-- The cross term is odd in the centered Gaussian coordinate, so its integral
    vanishes. -/
theorem stdGaussian_inner_zero (k : ℝ) (w : Signal d) :
    (∫ z : Signal d, ⟪k • z, w⟫_ℝ ∂stdGaussian (Signal d)) = 0 := by
  have h : Integrable (fun z : Signal d => k • z) (stdGaussian (Signal d)) :=
    IsGaussian.integrable_fun_id.smul k
  have he : (fun z : Signal d => ⟪k • z, w⟫_ℝ) = fun z => innerSL ℝ w (k • z) := by
    funext z
    rw [coe_innerSL_apply, real_inner_comm]
  rw [he, (innerSL ℝ w).integral_comp_comm h, integral_smul, integral_id_stdGaussian, smul_zero, map_zero]

theorem stdGaussian_square_split (k : ℝ) (w : Signal d) :
    (∫ z : Signal d, ‖k • z + w‖ ^ 2 ∂stdGaussian (Signal d)) =
      (∫ z : Signal d, ‖k • z‖ ^ 2 ∂stdGaussian (Signal d)) + ‖w‖ ^ 2 := by
  have hq : Integrable (fun z : Signal d => ‖k • z‖ ^ 2) (stdGaussian (Signal d)) := by
    simpa using stdGaussian_affine_sq_integrable k (0 : Signal d)
  have hi := (stdGaussian_inner_integrable k w).const_mul 2
  have hqi : Integrable (fun z : Signal d => ‖k • z‖ ^ 2 + 2 * ⟪k • z, w⟫_ℝ)
      (stdGaussian (Signal d)) := hq.add hi
  simp_rw [norm_add_sq_real]
  rw [integral_add hqi (integrable_const _), integral_add hq hi, integral_const_mul,
    stdGaussian_inner_zero, mul_zero, add_zero, integral_const, probReal_univ, one_smul]

theorem posterior_action_residual (σ α : ℝ) (y v z : Signal d) :
    α • updateSource σ α y z - v =
      ((α * σ) / scale (α * σ)) • z + (gain (α * σ) • y - v) := by
  rw [action_updateSource, add_sub_assoc]

/-- Unnormalized posterior cancellation for the centered action itself. -/
theorem posterior_centered_action_integral_zero (σ α : ℝ) (y : Signal d) :
    (∫ x, (noiseLikelihood (y - α • x)).toReal • (α • x - gain (α * σ) • y)
      ∂sourceLaw d σ) = 0 := by
  rw [posterior_integral_smul σ α y (f := fun x => α • x - gain (α * σ) • y) (by fun_prop)]
  simp_rw [posterior_action_residual σ α y, sub_self, add_zero]
  rw [integral_smul, integral_id_stdGaussian, smul_zero, smul_zero]

/-- Fixed-observation posterior square decomposition in arbitrary finite
    dimension. Both the slope and the source scale can be any real numbers. -/
theorem posterior_square (σ α : ℝ) (y v : Signal d) :
    (∫ x, (noiseLikelihood (y - α • x)).toReal * ‖α • x - v‖ ^ 2 ∂sourceLaw d σ) =
      (∫ x, (noiseLikelihood (y - α • x)).toReal *
        ‖α • x - gain (α * σ) • y‖ ^ 2 ∂sourceLaw d σ) +
      observationPDF (α * σ) y * ‖gain (α * σ) • y - v‖ ^ 2 := by
  change (∫ x, (noiseLikelihood (y - α • x)).toReal • ‖α • x - v‖ ^ 2 ∂sourceLaw d σ) =
    (∫ x, (noiseLikelihood (y - α • x)).toReal • ‖α • x - gain (α * σ) • y‖ ^ 2 ∂sourceLaw d σ) + _
  rw [posterior_integral_smul σ α y (f := fun x => ‖α • x - v‖ ^ 2) (by fun_prop),
    posterior_integral_smul σ α y (f := fun x => ‖α • x - gain (α * σ) • y‖ ^ 2) (by fun_prop)]
  simp_rw [posterior_action_residual σ α y, sub_self, add_zero, smul_eq_mul]
  rw [stdGaussian_square_split, mul_add]

/-- The same decomposition at the ENNReal cost interface, with no finiteness
    assumption on an external receiver law. -/
theorem posterior_lintegral_square (σ α : ℝ) (y v : Signal d) :
    (∫⁻ x, noiseLikelihood (y - α • x) * ENNReal.ofReal (‖α • x - v‖ ^ 2) ∂sourceLaw d σ) =
      (∫⁻ x, noiseLikelihood (y - α • x) * ENNReal.ofReal (‖α • x - gain (α * σ) • y‖ ^ 2)
        ∂sourceLaw d σ) +
      ENNReal.ofReal (observationPDF (α * σ) y) * ENNReal.ofReal (‖gain (α * σ) • y - v‖ ^ 2) := by
  rw [posterior_lintegral σ α y (fun x => ENNReal.ofReal (‖α • x - v‖ ^ 2)) (by fun_prop),
    posterior_lintegral σ α y (fun x => ENNReal.ofReal (‖α • x - gain (α * σ) • y‖ ^ 2)) (by fun_prop),
    sourceLaw_one_eq_std, ← mul_add]
  congr 1
  simp_rw [posterior_action_residual σ α y, sub_self, add_zero]
  let k := (α * σ) / scale (α * σ)
  let w := gain (α * σ) • y - v
  have hq : Integrable (fun z : Signal d => ‖k • z‖ ^ 2) (stdGaussian (Signal d)) := by
    simpa using stdGaussian_affine_sq_integrable k (0 : Signal d)
  rw [← ofReal_integral_eq_lintegral_ofReal (stdGaussian_affine_sq_integrable k w)
      (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hq (ae_of_all _ fun _ => sq_nonneg _),
    stdGaussian_square_split, ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)]

end
end Journal.Posterior

#print axioms Journal.Posterior.stdGaussian_inner_zero
#print axioms Journal.Posterior.posterior_centered_action_integral_zero
#print axioms Journal.Posterior.posterior_square
#print axioms Journal.Posterior.posterior_lintegral_square
