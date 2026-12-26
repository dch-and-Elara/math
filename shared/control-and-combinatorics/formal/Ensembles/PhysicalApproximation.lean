
import Gaussian.QuantumValueFinite
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

abbrev InputPair (d : ℕ) := Signal d × Signal d
abbrev ActionPair (d : ℕ) := Signal d × Signal d

noncomputable def referenceLaw (d : ℕ) (σ : ℝ) : Measure (InputPair d) :=
  (sourceLaw d σ).prod volume

/-- Original loss evaluated before changing the observation likelihood. -/
noncomputable def stageLoss {d : ℕ} (t : ℝ) (x u v : Signal d) : ℝ≥0∞ :=
  ENNReal.ofReal t * ENNReal.ofReal (‖u - x‖ ^ 2) +
    ENNReal.ofReal (‖u - v‖ ^ 2)

/-- Integrand for the original cost against the unweighted static kernel. -/
noncomputable def physicalPayoff {d : ℕ} (t : ℝ) (xy : InputPair d)
    (uv : ActionPair d) : ℝ≥0∞ :=
  noiseLikelihood (xy.2 - uv.1) * stageLoss t xy.1 uv.1 uv.2

theorem measurable_stageLoss (d : ℕ) (t : ℝ) :
    Measurable (fun s : Transcript d => stageLoss t s.1.1 s.2.1 s.2.2) := by
  unfold stageLoss
  fun_prop

theorem measurable_physicalPayoff (d : ℕ) (t : ℝ) :
    Measurable (fun s : Transcript d => physicalPayoff t s.1 s.2) :=
  ((noiseLikelihood_measurable d).comp (by fun_prop)).mul (measurable_stageLoss d t)

theorem policyCost_eq_reference_lintegral {d : ℕ} (σ t : ℝ) (p : NonSignalingPolicy d) :
    policyCost σ t p =
      ∫⁻ xy, ∫⁻ uv, physicalPayoff t xy uv ∂p.joint xy ∂referenceLaw d σ := by
  have hl : Measurable (fun s : Transcript d => noiseLikelihood (s.1.2 - s.2.1)) :=
    (noiseLikelihood_measurable d).comp (by fun_prop)
  change (∫⁻ s, stageLoss t s.1.1 s.2.1 s.2.2 ∂actualLaw σ p) = _
  unfold actualLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hl (measurable_stageLoss d t)]
  exact Measure.lintegral_compProd (measurable_physicalPayoff d t)

/-- A bound on both actions under each unweighted static input law. -/
def BoundedStaticActions {d : ℕ} (p : NonSignalingPolicy d) (R : ℝ) : Prop :=
  ∀ xy, ∀ᵐ uv ∂p.joint xy, ‖uv.1‖ ≤ R ∧ ‖uv.2‖ ≤ R

private theorem norm_sub_sq_le {d : ℕ} (u v : Signal d) :
    ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  calc
    _ ≤ (‖u‖ + ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    _ ≤ _ := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

noncomputable def wideGaussian {d : ℕ} (y : Signal d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(‖y‖ ^ 2) / 4))

theorem measurable_wideGaussian (d : ℕ) : Measurable (wideGaussian (d := d)) := by
  unfold wideGaussian
  fun_prop

theorem wideGaussian_integral_lt_top (d : ℕ) :
    (∫⁻ y : Signal d, wideGaussian y) < ⊤ := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (1 / 4 : ℂ)) (by norm_num) 0 (0 : Signal d)
  have hi' : Integrable (fun y : Signal d => Real.exp (-(‖y‖ ^ 2) / 4)) := by
    convert hi.norm using 1
    ext y
    rw [Complex.norm_exp]
    congr 1
    rw [← Complex.ofReal_pow]
    simp only [zero_mul, add_zero, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  unfold wideGaussian
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ (fun _ => (Real.exp_pos _).le))]
  exact ENNReal.ofReal_lt_top

noncomputable def envelopeAmplitude (d : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (R ^ 2 / 2) / Real.sqrt (2 * Real.pi) ^ d)

noncomputable def sourceQuadraticEnvelope {d : ℕ} (R t : ℝ) (x : Signal d) : ℝ≥0∞ :=
  (ENNReal.ofReal t * 2) * ENNReal.ofReal (R ^ 2 + ‖x‖ ^ 2) +
    ENNReal.ofReal (4 * R ^ 2)

/-- An integrable envelope uniform over kernels and Hilbert dimensions at a
fixed action cutoff R. -/
noncomputable def physicalPayoffEnvelope {d : ℕ} (R t : ℝ) (xy : InputPair d) : ℝ≥0∞ :=
  envelopeAmplitude d R * (sourceQuadraticEnvelope R t xy.1 * wideGaussian xy.2)

theorem measurable_sourceQuadraticEnvelope (d : ℕ) (R t : ℝ) :
    Measurable (sourceQuadraticEnvelope (d := d) R t) := by
  unfold sourceQuadraticEnvelope
  fun_prop

theorem measurable_physicalPayoffEnvelope (d : ℕ) (R t : ℝ) :
    Measurable (physicalPayoffEnvelope (d := d) R t) :=
  measurable_const.mul (((measurable_sourceQuadraticEnvelope d R t).comp measurable_fst).mul
    ((measurable_wideGaussian d).comp measurable_snd))

theorem sourceQuadraticEnvelope_integral_lt_top (d : ℕ) (R σ t : ℝ) :
    (∫⁻ x, sourceQuadraticEnvelope (d := d) R t x ∂sourceLaw d σ) < ⊤ := by
  unfold sourceQuadraticEnvelope
  have hm : Measurable (fun x : Signal d => ENNReal.ofReal (‖x‖ ^ 2)) := by fun_prop
  have hs : Measurable (fun x : Signal d => ENNReal.ofReal (R ^ 2 + ‖x‖ ^ 2)) := by fun_prop
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hs]
  simp_rw [ENNReal.ofReal_add (sq_nonneg R) (sq_nonneg (‖_‖)),
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have ht : ENNReal.ofReal t * 2 < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ht
    (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, source_secondMoment_finite d σ⟩),
      ENNReal.ofReal_lt_top⟩

theorem physicalPayoffEnvelope_integral_lt_top (d : ℕ) (R σ t : ℝ) :
    (∫⁻ xy, physicalPayoffEnvelope (d := d) R t xy ∂referenceLaw d σ) < ⊤ := by
  unfold physicalPayoffEnvelope referenceLaw
  have hm : Measurable (fun xy : InputPair d => sourceQuadraticEnvelope R t xy.1 * wideGaussian xy.2) :=
    ((measurable_sourceQuadraticEnvelope d R t).comp measurable_fst).mul
      ((measurable_wideGaussian d).comp measurable_snd)
  rw [lintegral_const_mul _ hm,
    lintegral_prod_mul (measurable_sourceQuadraticEnvelope d R t).aemeasurable
      (measurable_wideGaussian d).aemeasurable]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (sourceQuadraticEnvelope_integral_lt_top d R σ t)
      (wideGaussian_integral_lt_top d))

theorem noiseLikelihood_le_wideGaussian {d : ℕ} {R : ℝ} {u y : Signal d}
    (hR : 0 ≤ R) (hu : ‖u‖ ≤ R) :
    noiseLikelihood (y - u) ≤ envelopeAmplitude d R * wideGaussian y := by
  have hrad : ‖y‖ ^ 2 ≤ 2 * (‖y - u‖ ^ 2 + ‖u‖ ^ 2) := by
    simpa only [sub_neg_eq_add, sub_add_cancel, norm_neg] using norm_sub_sq_le (y - u) (-u)
  have hu2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have he : -(‖y - u‖ ^ 2) / 2 ≤ R ^ 2 / 2 + -(‖y‖ ^ 2) / 4 := by linarith
  unfold noiseLikelihood envelopeAmplitude wideGaussian
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)

theorem physicalPayoff_le_envelope {d : ℕ} {R t : ℝ} {xy : InputPair d} {uv : ActionPair d}
    (hR : 0 ≤ R) (hu : ‖uv.1‖ ≤ R) (hv : ‖uv.2‖ ≤ R) :
    physicalPayoff t xy uv ≤ physicalPayoffEnvelope R t xy := by
  have hu2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hv2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have he : ENNReal.ofReal (‖uv.1 - xy.1‖ ^ 2) ≤ 2 * ENNReal.ofReal (R ^ 2 + ‖xy.1‖ ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal (2 * (R ^ 2 + ‖xy.1‖ ^ 2)) :=
        ENNReal.ofReal_le_ofReal (by linarith [norm_sub_sq_le uv.1 xy.1])
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hr : ENNReal.ofReal (‖uv.1 - uv.2‖ ^ 2) ≤ ENNReal.ofReal (4 * R ^ 2) :=
    ENNReal.ofReal_le_ofReal (by linarith [norm_sub_sq_le uv.1 uv.2])
  have hc : stageLoss t xy.1 uv.1 uv.2 ≤ sourceQuadraticEnvelope R t xy.1 := by
    unfold stageLoss sourceQuadraticEnvelope
    rw [mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) hr
  unfold physicalPayoff physicalPayoffEnvelope
  calc
    _ ≤ (envelopeAmplitude d R * wideGaussian xy.2) * sourceQuadraticEnvelope R t xy.1 :=
      mul_le_mul' (noiseLikelihood_le_wideGaussian hR hu) hc
    _ = _ := by rw [mul_assoc, mul_comm (wideGaussian xy.2)]

/-- Error of two static measures tested against bounded nonnegative functions.
Uniform rectangle control alone is not used as a substitute for this bound. -/
def BoundedTestError {α : Type*} [MeasurableSpace α] (μ ν : Measure α) (δ : ℝ≥0∞) : Prop :=
  ∀ B : ℝ≥0∞, ∀ f : α → ℝ≥0∞, Measurable f → (∀ a, f a ≤ B) →
    (∫⁻ a, f a ∂μ) ≤ (∫⁻ a, f a ∂ν) + δ * B

/-- The actual cost comparison for bounded actions. The coefficient is the integral
of a specific finite Gaussian envelope, independent of the strategy dimension. -/
theorem policyCost_le_of_boundedTestError {d : ℕ} {σ t R : ℝ}
    {p q : NonSignalingPolicy d} {δ : ℝ≥0∞}
    (hR : 0 ≤ R) (hp : BoundedStaticActions p R) (hq : BoundedStaticActions q R)
    (hδ : ∀ xy, BoundedTestError (p.joint xy) (q.joint xy) δ) :
    policyCost σ t p ≤ policyCost σ t q +
      δ * ∫⁻ xy, physicalPayoffEnvelope R t xy ∂referenceLaw d σ := by
  let E := physicalPayoffEnvelope (d := d) R t
  let f (xy : InputPair d) (uv : ActionPair d) := physicalPayoff t xy uv
  have hm : Measurable (fun s : Transcript d => f s.1 s.2) := measurable_physicalPayoff d t
  have hEm : Measurable E := measurable_physicalPayoffEnvelope d R t
  have hcompare (xy : InputPair d) :
      (∫⁻ uv, f xy uv ∂p.joint xy) ≤ (∫⁻ uv, f xy uv ∂q.joint xy) + δ * E xy := by
    let g (uv : ActionPair d) := min (f xy uv) (E xy)
    have hg : Measurable g := (hm.comp (measurable_prodMk_left (x := xy))).min measurable_const
    have hgp : (∫⁻ uv, g uv ∂p.joint xy) = ∫⁻ uv, f xy uv ∂p.joint xy :=
      lintegral_congr_ae ((hp xy).mono fun uv huv =>
        min_eq_left (physicalPayoff_le_envelope hR huv.1 huv.2))
    have hgq : (∫⁻ uv, g uv ∂q.joint xy) = ∫⁻ uv, f xy uv ∂q.joint xy :=
      lintegral_congr_ae ((hq xy).mono fun uv huv =>
        min_eq_left (physicalPayoff_le_envelope hR huv.1 huv.2))
    simpa only [hgp, hgq] using hδ xy (E xy) g hg (fun _ => min_le_right _ _)
  rw [policyCost_eq_reference_lintegral, policyCost_eq_reference_lintegral]
  calc
    _ ≤ ∫⁻ xy, (∫⁻ uv, f xy uv ∂q.joint xy) + δ * E xy ∂referenceLaw d σ :=
      lintegral_mono hcompare
    _ = _ := by
      have hErr : Measurable (fun xy => δ * E xy) := measurable_const.mul hEm
      rw [lintegral_add_right _ hErr, lintegral_const_mul _ hEm]

#print axioms policyCost_eq_reference_lintegral
#print axioms physicalPayoffEnvelope_integral_lt_top
#print axioms policyCost_le_of_boundedTestError

end Journal.Gaussian
