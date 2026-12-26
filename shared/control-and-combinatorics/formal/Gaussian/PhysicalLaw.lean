
import Gaussian.GaussianModel
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.LIntegral

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open WithLp

/-- The radial likelihood agrees with the product of unit Gaussian densities. -/
theorem noiseLikelihood_toLp {d : ℕ} (x : Fin d → ℝ) :
    noiseLikelihood (toLp 2 x) =
      ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
  unfold noiseLikelihood
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib, inv_pow, div_eq_mul_inv, mul_comm]

theorem noiseLikelihood_integrates_to_one (d : ℕ) :
    (∫⁻ n : Signal d, noiseLikelihood n) = 1 := by
  have hpres := PiLp.volume_preserving_toLp (Fin d)
  rw [← hpres.map_eq,
    lintegral_map (noiseLikelihood_measurable d) hpres.measurable]
  simp_rw [noiseLikelihood_toLp]
  have hint : Integrable (fun x : Fin d → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)) :=
    Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)))]
  rw [integral_fintype_prod_volume_eq_prod]
  simp [integral_gaussianPDFReal_eq_one]

/-- The sender's static marginal, evaluated at an arbitrary fixed receiver input. -/
noncomputable def NonSignalingPolicy.senderMarginal {d : ℕ}
    (p : NonSignalingPolicy d) (x : Signal d) : Measure (Signal d) :=
  (p.joint (x, 0)).map Prod.fst

instance senderMarginal_probability {d : ℕ} (p : NonSignalingPolicy d) (x : Signal d) :
    IsProbabilityMeasure (p.senderMarginal x) := by
  unfold NonSignalingPolicy.senderMarginal
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance

/-- In the actual law, (X,U) is distributed by the source and the sender
marginal. Independently, Y−U has the unit Gaussian density. This factorization
uses the sender marginal before any conditioning on receiver outcomes. -/
theorem actualLaw_lintegral_sender_noise {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d)
    {f : (Signal d × Signal d) × Signal d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f ((s.1.1, s.2.1), s.1.2 - s.2.1) ∂actualLaw σ p) =
      ∫⁻ x, ∫⁻ u, ∫⁻ n, f ((x, u), n) * noiseLikelihood n ∂volume
        ∂p.senderMarginal x ∂sourceLaw d σ := by
  let g : Transcript d → ℝ≥0∞ :=
    fun s => noiseLikelihood (s.1.2 - s.2.1) * f ((s.1.1, s.2.1), s.1.2 - s.2.1)
  have hg : Measurable g := by
    dsimp only [g]
    apply (noiseLikelihood_measurable d |>.comp (by fun_prop)).mul
    exact hf.comp (by fun_prop)
  unfold actualLaw
  have hl : Measurable (fun s : Transcript d => noiseLikelihood (s.1.2 - s.2.1)) :=
    (noiseLikelihood_measurable d).comp (by fun_prop)
  have hF : Measurable (fun s : Transcript d => f ((s.1.1, s.2.1), s.1.2 - s.2.1)) :=
    hf.comp (by fun_prop)
  rw [lintegral_withDensity_eq_lintegral_mul _ hl hF]
  change (∫⁻ s, g s ∂(((sourceLaw d σ).prod volume).compProd p.joint)) = _
  rw [Measure.lintegral_compProd hg]
  rw [lintegral_prod _ (hg.lintegral_kernel_prod_right' (κ := p.joint)).aemeasurable]
  refine lintegral_congr fun x => ?_
  have ho (y : Signal d) :
      (∫⁻ v, g ((x, y), v) ∂p.joint (x, y)) =
        ∫⁻ u, noiseLikelihood (y - u) * f ((x, u), y - u) ∂p.senderMarginal x := by
    have hm : Measurable (fun u : Signal d =>
        noiseLikelihood (y - u) * f ((x, u), y - u)) :=
      ((noiseLikelihood_measurable d).comp (by fun_prop)).mul (hf.comp (by fun_prop))
    rw [NonSignalingPolicy.senderMarginal, ← p.sender_local x y 0,
      lintegral_map hm measurable_fst]
  simp_rw [ho]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun u => ?_
    simpa only [mul_comm] using
      (lintegral_sub_right_eq_self (μ := volume)
        (fun n => noiseLikelihood n * f ((x, u), n)) u)
  · have hsub : Measurable (fun yu : Signal d × Signal d => yu.1 - yu.2) := by fun_prop
    have harg : Measurable (fun yu : Signal d × Signal d => ((x, yu.2), yu.1 - yu.2)) := by fun_prop
    exact (((noiseLikelihood_measurable d).comp hsub).mul (hf.comp harg)).aemeasurable

instance actualLaw_probability {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d) :
    IsProbabilityMeasure (actualLaw σ p) where
  measure_univ := by
    rw [← lintegral_one]
    change (∫⁻ s : Transcript d, (fun _ : (Signal d × Signal d) × Signal d => (1 : ℝ≥0∞))
      ((s.1.1, s.2.1), s.1.2 - s.2.1) ∂actualLaw σ p) = 1
    rw [actualLaw_lintegral_sender_noise σ p measurable_const]
    simp [noiseLikelihood_integrates_to_one]

#print axioms noiseLikelihood_integrates_to_one
#print axioms actualLaw_lintegral_sender_noise
#print axioms actualLaw_probability

end Journal.Gaussian
