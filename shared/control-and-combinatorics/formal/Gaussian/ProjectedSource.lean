import Gaussian.Randomization
import Gaussian.RareParameters
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal NNReal

variable {d : ℕ} {σ : ℝ}

noncomputable def projection (σ : ℝ) (e x : Signal d) := ⟪e, x⟫ / σ

theorem unit_projection_law (hs : 0 < σ) {e : Signal d} (he : ‖e‖ = 1) :
    MeasurePreserving (projection σ e) (sourceLaw d σ) (gaussianReal 0 1) := by
  have hm : Measurable (projection σ e) := by unfold projection; fun_prop
  refine ⟨hm, ?_⟩
  rw [sourceLaw, Measure.map_map hm (by fun_prop)]
  have hi := (measurePreserving_inner_multivariateGaussian (μ := 0)
    (Matrix.PosSemidef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef) e).map_eq
  have hee : WithLp.ofLp e ⬝ᵥ WithLp.ofLp e = 1 := by
    have h := real_inner_self_eq_norm_sq e
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, he, one_pow] at h
    exact h
  have heq : projection σ e ∘ (fun x => σ • x) = fun x => ⟪e, x⟫ := by
    ext x
    simp [projection, inner_smul_right, mul_div_cancel_left₀, hs.ne']
  rw [heq]
  simpa only [multivariateGaussian_zero_one, inner_zero_right, Matrix.one_mulVec, hee,
    Real.toNNReal_one] using hi

/-- Exact density after zooming into a univariate Gaussian tail. The integral
ranges over the excess above the cut, with no limiting substitutions. -/
theorem projected_shift_integral (hs : 0 < σ) {e : Signal d} (he : ‖e‖ = 1)
    {R : ℝ} (hR : 0 < R) (A : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x, g (R * (projection σ e x - A)) ∂sourceLaw d σ) =
      (∫ u : ℝ, gaussianPDFReal 0 1 (A + u / R) * g u) / R := by
  have hl := unit_projection_law hs he
  let G : ℝ → ℝ := fun v => g (R * (v - A))
  have hG : Measurable G := hg.comp (by fun_prop : Measurable (fun v : ℝ => R * (v - A)))
  have hmap := integral_map (μ := sourceLaw d σ) hl.measurable.aemeasurable
    hG.aestronglyMeasurable
  rw [hl.map_eq, gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
    (ae_of_all _ (fun _ => gaussianPDF_lt_top))] at hmap
  simp only [toReal_gaussianPDF, smul_eq_mul] at hmap
  let F : ℝ → ℝ := fun v => gaussianPDFReal 0 1 v * G v
  change (∫ x, G (projection σ e x) ∂sourceLaw d σ) = _
  rw [← hmap]
  have heq := Measure.integral_comp_div (fun x => F (A + x)) R
  rw [integral_add_left_eq_self, abs_of_pos hR, smul_eq_mul] at heq
  have e1 (u : ℝ) : F (A + u / R) = gaussianPDFReal 0 1 (A + u / R) * g u := by
    simp only [F, G, add_sub_cancel_left, mul_div_cancel₀ _ hR.ne']
  simp_rw [e1] at heq
  rw [heq, mul_div_cancel_left₀ _ hR.ne']

theorem projected_tail_integral (hs : 0 < σ) {e : Signal d} (he : ‖e‖ = 1)
    {R : ℝ} (hR : 0 < R) (A : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x in {x | A < projection σ e x}, g (R * (projection σ e x - A)) ∂sourceLaw d σ) =
      (∫ u : ℝ in Ioi 0, gaussianPDFReal 0 1 (A + u / R) * g u) / R := by
  have hmeas : Measurable (projection σ e) := (unit_projection_law hs he).measurable
  rw [← integral_indicator (measurableSet_lt measurable_const hmeas),
      ← integral_indicator measurableSet_Ioi]
  have h := projected_shift_integral hs he hR A (hg.indicator (measurableSet_Ioi (a := 0)))
  have hz (x : Signal d) : 0 < R * (projection σ e x - A) ↔ A < projection σ e x := by
    rw [mul_pos_iff_of_pos_left hR, sub_pos]
  simpa only [indicator, mem_ofPred_eq, mem_Ioi, hz, mul_ite_zero] using h

#print axioms unit_projection_law
#print axioms projected_tail_integral
end Journal.Gaussian

