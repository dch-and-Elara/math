import LinearControl.HilbertSchmidt
import Gaussian.SourceMoment
import Mathlib.Probability.Moments.Variance

namespace Journal.LinearControl

open Journal.Gaussian MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace

private theorem scalar_affine_secondMoment {d : ℕ}
    (L : StrongDual ℝ (Signal d)) (σ b : ℝ) :
    (∫ x, (L x + b) ^ 2 ∂sourceLaw d σ) = σ ^ 2 * ‖L‖ ^ 2 + b ^ 2 := by
  let μ := stdGaussian (Signal d)
  let G (x : Signal d) : ℝ := σ * L x
  let H (x : Signal d) : ℝ := G x + b
  have hL : MemLp (L : Signal d → ℝ) 2 μ :=
    L.comp_memLp' (IsGaussian.memLp_two_id (μ := μ))
  have hG : MemLp G 2 μ := hL.const_mul σ
  have hH : MemLp H 2 μ := hG.add (memLp_const b)
  have hm : ∫ x, H x ∂μ = b := by
    rw [show H = fun x => G x + b from rfl,
      integral_add (hG.integrable one_le_two) (integrable_const b),
      integral_const, show G = fun x => σ * L x from rfl, integral_const_mul,
      integral_strongDual_stdGaussian, mul_zero, zero_add]
    simp [μ]
  have hV : variance H μ = σ ^ 2 * ‖L‖ ^ 2 := by
    rw [show H = fun x => G x + b from rfl, variance_add_const hG.aestronglyMeasurable]
    have hv := variance_const_mul σ (L : Signal d → ℝ) μ
    change variance G μ = σ ^ 2 * variance L μ at hv
    rw [hv, variance_dual_stdGaussian]
  have hVS := variance_eq_sub hH
  change variance H μ = (∫ x, (H x) ^ 2 ∂μ) - (∫ x, H x ∂μ) ^ 2 at hVS
  rw [hV, hm] at hVS
  rw [sourceLaw, integral_map (by fun_prop) (by fun_prop)]
  change (∫ x, (L (σ • x) + b) ^ 2 ∂μ) = _
  simp only [map_smul, smul_eq_mul]
  change (∫ x, (H x) ^ 2 ∂μ) = _
  linarith only [hVS]

theorem integrable_source_affine_sq {d : ℕ} (σ : ℝ)
    (A : Signal d →L[ℝ] Signal d) (c : Signal d) :
    Integrable (fun x => ‖A x + c‖ ^ 2) (sourceLaw d σ) := by
  have := sourceLaw_isGaussian d σ
  have hA : MemLp (A : Signal d → Signal d) 2 (sourceLaw d σ) :=
    A.comp_memLp' (IsGaussian.memLp_two_id (μ := sourceLaw d σ))
  exact (hA.add (memLp_const c)).integrable_norm_pow (by decide)

private theorem innerClm_norm {d : ℕ} (A : Signal d →L[ℝ] Signal d) (e : Signal d) :
    ‖(innerSL ℝ e).comp A‖ = ‖A.toLinearMap.adjoint e‖ := by
  have he : (innerSL ℝ e).comp A = innerSL ℝ (A.toLinearMap.adjoint e) := by
    ext x
    exact (LinearMap.adjoint_inner_left A.toLinearMap x e).symm
  rw [he, innerSL_apply_norm]

/-- Exact second moment of an affine image of the actual source law.
The formula holds at zero variance as well. -/
theorem source_affine_secondMoment {d : ℕ} (σ : ℝ)
    (A : Signal d →L[ℝ] Signal d) (c : Signal d) :
    (∫ x, ‖A x + c‖ ^ 2 ∂sourceLaw d σ) = σ ^ 2 * hsSq A.toLinearMap + ‖c‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let L (i : Fin d) := (innerSL ℝ (e i)).comp A
  let F (i : Fin d) (x : Signal d) := (L i x + ⟪e i, c⟫) ^ 2
  have hF (i : Fin d) : Integrable (F i) (sourceLaw d σ) := by
    have := sourceLaw_isGaussian d σ
    have hLp : MemLp (L i : Signal d → ℝ) 2 (sourceLaw d σ) :=
      (L i).comp_memLp' (IsGaussian.memLp_two_id (μ := sourceLaw d σ))
    have hi := (hLp.add (memLp_const ⟪e i, c⟫)).integrable_norm_pow (by decide)
    simpa only [F, Pi.add_apply, Real.norm_eq_abs, sq_abs] using hi
  have he (x : Signal d) : ‖A x + c‖ ^ 2 = ∑ i, F i x := by
    rw [← e.sum_sq_inner_right]
    simp only [F, L, ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_add_right]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hF i)]
  simp_rw [F, scalar_affine_secondMoment, L, innerClm_norm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hsSq_eq_adjoint_rows, e.sum_sq_inner_right]

theorem lintegral_source_affine_sq {d : ℕ} (σ : ℝ)
    (A : Signal d →L[ℝ] Signal d) (c : Signal d) :
    (∫⁻ x, ENNReal.ofReal (‖A x + c‖ ^ 2) ∂sourceLaw d σ) =
      ENNReal.ofReal (σ ^ 2 * hsSq A.toLinearMap + ‖c‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_source_affine_sq σ A c)
    (ae_of_all _ (fun _ => sq_nonneg _)), source_affine_secondMoment]

#print axioms Journal.LinearControl.source_affine_secondMoment
#print axioms Journal.LinearControl.lintegral_source_affine_sq

end Journal.LinearControl
