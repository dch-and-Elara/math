import OuterSource.Affine
import SourceUpper.Tail

namespace Journal.OuterReceiver

open Gaussian Gaussian.Threshold Comparison Posterior Journal.Localization SourceUpper
  Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

noncomputable section

variable {d : ℕ}

@[fun_prop] theorem measurable_observation :
    Measurable (fun s : Transcript d => s.1.2) := measurable_snd.comp measurable_fst

theorem observationPDF_eq_referenceDensity (b : ℝ) (y : Signal d) :
    ENNReal.ofReal (observationPDF b y) = referenceDensity d (scale b) y := by
  let v := variance b
  have hv : 0 < v := variance_pos b
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  unfold referenceDensity noiseLikelihood
  rw [← ENNReal.ofReal_mul (by have := scale_pos b; positivity)]
  congr 1
  change Real.exp (-‖y‖ ^ 2 / (2*v)) / (Real.sqrt (2*Real.pi*v)) ^ d =
    (Real.sqrt v ^ d)⁻¹ * (Real.exp (-‖(Real.sqrt v)⁻¹ • y‖ ^ 2 / 2) / Real.sqrt (2*Real.pi) ^ d)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), mul_pow, inv_pow,
    Real.sq_sqrt hv.le, Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi) v, mul_pow]
  rw [show -(v⁻¹ * ‖y‖ ^ 2) / 2 = -‖y‖ ^ 2 / (2 * v) by field_simp]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The observation of the affine comparison law is a centered Gaussian
of variance (1+(aσ)^2), independently of the original policy. -/
theorem affine_observation_map (σ a : ℝ) (p : NonSignalingPolicy d) :
    (law σ p (affineAction a)).map (fun s : Transcript d => s.1.2) =
      sourceLaw d (scale (a * σ)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg measurable_observation]
  let f : Signal d × ReceiverMark d → ℝ≥0∞ := fun z => g z.2.1
  have hf : Measurable f := hg.comp (measurable_fst.comp measurable_snd)
  have h := OuterSource.affine_lintegral_posterior σ a p hf
  change (∫⁻ s, g s.1.2 ∂law σ p (affineAction a)) =
    ∫⁻ r, ENNReal.ofReal (observationPDF (a * σ) r.1) *
      (∫⁻ _z, g r.1 ∂sourceLaw d 1) ∂receiverBase p at h
  simp only [lintegral_const, measure_univ, mul_one, observationPDF_eq_referenceDensity] at h
  rw [h]
  let G : ReceiverMark d → ℝ≥0∞ := fun r => referenceDensity d (scale (a * σ)) r.1 * g r.1
  have hg' : Measurable G :=
    ((measurable_referenceDensity d _).mul hg).comp measurable_fst
  change (∫⁻ r, G r ∂receiverBase p) = _
  rw [receiverBase, Measure.lintegral_compProd hg']
  change (∫⁻ y, ∫⁻ _v, referenceDensity d (scale (a * σ)) y * g y ∂receiverKernel p y) = _
  simp only [lintegral_const, measure_univ, mul_one]
  rw [sourceLaw_eq_referenceDensity d (scale_pos (a * σ)),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_referenceDensity d _) hg]
  rfl

/-- A closed observation tail, used as an upper envelope for the strict
complement of the central observation ball. -/
def observationTail (d : ℕ) (M t : ℝ) : Set (Transcript d) :=
  (fun s : Transcript d => s.1.2) ⁻¹' SourceUpper.sourceTail d M t

theorem observationTail_measurable (d : ℕ) (M t : ℝ) :
    MeasurableSet (observationTail d M t) :=
  measurable_observation (sourceTail_measurable d M t)

private theorem sourceLaw_map_from_two (d : ℕ) (τ : ℝ) :
    (sourceLaw d 2).map (fun x : Signal d => (τ/2) • x) = sourceLaw d τ := by
  unfold sourceLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, smul_smul]
  rw [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem sourceTail_le_scale_two (d : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ2 : τ ≤ 2) (M t : ℝ) :
    sourceLaw d τ (SourceUpper.sourceTail d M t) ≤ sourceLaw d 2 (SourceUpper.sourceTail d M t) ∧
      (∫ x in SourceUpper.sourceTail d M t, ‖x‖^2 ∂sourceLaw d τ) ≤
        ∫ x in SourceUpper.sourceTail d M t, ‖x‖^2 ∂sourceLaw d 2 := by
  let g : Signal d → Signal d := fun x => (τ/2) • x
  let S := SourceUpper.sourceTail d M t
  have hg : Measurable g := by unfold g; fun_prop
  have hs : MeasurableSet S := sourceTail_measurable d M t
  have hnorm (x : Signal d) : ‖g x‖ ≤ ‖x‖ := by
    unfold g
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hsub : g ⁻¹' S ⊆ S := by
    intro x hx
    exact (show M * observationScale t ≤ ‖g x‖ from hx).trans (hnorm x)
  have hm : (sourceLaw d 2).map g = sourceLaw d τ := sourceLaw_map_from_two d τ
  change sourceLaw d τ S ≤ sourceLaw d 2 S ∧
    (∫ x in S, ‖x‖^2 ∂sourceLaw d τ) ≤ ∫ x in S, ‖x‖^2 ∂sourceLaw d 2
  rw [← hm, Measure.map_apply hg hs]
  refine ⟨measure_mono hsub, ?_⟩
  rw [setIntegral_map hs
    (show AEStronglyMeasurable (fun x : Signal d => ‖x‖^2) ((sourceLaw d 2).map g) from
      (measurable_id.norm.pow_const 2).aestronglyMeasurable) hg.aemeasurable]
  have hi := source_square_integrable d 2
  have hig : Integrable (fun x : Signal d => ‖g x‖^2) (sourceLaw d 2) := by
    simp only [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ τ/2 by positivity), mul_pow]
    exact hi.const_mul _
  refine (setIntegral_mono hig.restrict hi.restrict fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2).trans ?_
  exact setIntegral_mono_set hi.restrict (ae_of_all _ fun _ => sq_nonneg _)
    (Eventually.of_forall hsub)

theorem affine_scale_eventually_le_two (σ : ℝ) :
    ∀ᶠ t in cheapLimit, scale (affineSlope σ t * σ) ≤ 2 := by
  have h := ((affineSlope_zero_limit σ).mul_const σ).abs
  simp only [zero_mul, abs_zero] at h
  filter_upwards [h.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with t ht
  have ht' : |affineSlope σ t * σ| < 1 := ht
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ht'.le 2
  rw [sq_abs, one_pow] at hsq
  unfold scale Posterior.variance
  calc
    _ ≤ Real.sqrt (4 : ℝ) := Real.sqrt_le_sqrt (by linarith)
    _ = _ := by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

/-- Both the affine observation tail probability and its unnormalized
second moment have any fixed exponent below the envelope rate (M^2/4). -/
theorem affine_observationTail_eventually_le (d : ℕ) (σ : ℝ) {M ξ : ℝ}
    (hM : 0 < M) (hξ : 0 < ξ) (hξM : ξ < M ^ 2 / 4) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d,
      let μ := law σ p (affineAction (affineSlope σ t))
      μ.real (observationTail d M t) ≤ t^ξ ∧
        (∫ s in observationTail d M t, ‖s.1.2‖^2 ∂μ) ≤ t^ξ := by
  have htail := eventually_sourceTail_le d (σ := 2) (by norm_num) hM hξ (by simpa only [show (2:ℝ)^2 = 4 by norm_num] using hξM)
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  filter_upwards [ht0, affine_scale_eventually_le_two σ, htail] with t ht hscale htail
  intro p
  let μ := law σ p (affineAction (affineSlope σ t))
  let τ := scale (affineSlope σ t * σ)
  let S := SourceUpper.sourceTail d M t
  have hs : MeasurableSet S := sourceTail_measurable d M t
  have hmap : μ.map (fun s : Transcript d => s.1.2) = sourceLaw d τ :=
    affine_observation_map σ (affineSlope σ t) p
  have hdom := sourceTail_le_scale_two d (scale_pos _).le hscale M t
  change μ.real (observationTail d M t) ≤ t^ξ ∧
    (∫ s in observationTail d M t, ‖s.1.2‖^2 ∂μ) ≤ t^ξ
  constructor
  · unfold Measure.real observationTail
    change (μ ((fun s : Transcript d => s.1.2) ⁻¹' S)).toReal ≤ _
    rw [← Measure.map_apply measurable_observation hs, hmap]
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdom.1.trans htail.1)
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)] using hm
  · change (∫ s in (fun s : Transcript d => s.1.2) ⁻¹' S, ‖s.1.2‖^2 ∂μ) ≤ _
    rw [← setIntegral_map hs
      (show AEStronglyMeasurable (fun y : Signal d => ‖y‖^2) (μ.map (fun s => s.1.2)) from
        (measurable_id.norm.pow_const 2).aestronglyMeasurable) measurable_observation.aemeasurable, hmap]
    exact hdom.2.trans htail.2

end

#print axioms affine_observation_map
#print axioms affine_observationTail_eventually_le

end Journal.OuterReceiver
