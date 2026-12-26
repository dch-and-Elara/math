import Gaussian.OfferWidth

namespace Journal.Receiver
open Journal.Gaussian Gaussian.Threshold Filter MeasureTheory ProbabilityTheory Journal.Readout
open scoped Topology ENNReal

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

noncomputable def oneDimOverlap (σ m z t : ℝ) (i : Label) (v : ℝ) := overlapFactor
  (Cell.receiverWeight * scalarDensity (outputScale σ t) v)
  (Cell.activationWeight * assignedMass σ m t i * phi (v - height σ (observationScale t) z))

noncomputable def singlePenalty (σ m z r t : ℝ) (i : Label) :=
  offeredWidth σ z r t ^ 2 * ∫ v, oneDimOverlap σ m z t i v

theorem oneDimOverlap_nonneg (σ m z t : ℝ) (i : Label) (v : ℝ) :
    0 ≤ oneDimOverlap σ m z t i v := by
  have ha := mul_pos Cell.receiverWeight_pos (scalarDensity_pos (outputScale_pos σ t) v)
  have hb := mul_nonneg (mul_nonneg Cell.activationWeight_pos.le
    (show 0 ≤ assignedMass σ m t i from measureReal_nonneg))
    (phi_pos (v - height σ (observationScale t) z)).le
  exact div_nonneg (mul_nonneg ha.le hb) (add_nonneg ha.le hb)

theorem oneDimOverlap_integrable (σ m z t : ℝ) (i : Label) :
    Integrable (oneDimOverlap σ m z t i) := by
  let H := height σ (observationScale t) z
  let w := Cell.activationWeight * assignedMass σ m t i
  have hw : 0 ≤ w := mul_nonneg Cell.activationWeight_pos.le measureReal_nonneg
  have hm : Measurable (scalarDensity (outputScale σ t)) :=
    measurable_const.mul ((measurable_gaussianPDFReal 0 1).comp (measurable_id.div measurable_const))
  have hφ : Measurable (fun v => phi (v-H)) :=
    (measurable_gaussianPDFReal 0 1).comp (measurable_id.sub measurable_const)
  have h1 : Measurable (oneDimOverlap σ m z t i) := by
    have ha := (measurable_const (a := Cell.receiverWeight)).mul hm
    have hb := (measurable_const (a := w)).mul hφ
    exact (ha.mul hb).div (ha.add hb)
  apply ((integrable_gaussianPDFReal H 1).const_mul w).mono' h1.aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_of_nonneg (oneDimOverlap_nonneg σ m z t i v)]
  have ha := mul_pos Cell.receiverWeight_pos (scalarDensity_pos (outputScale_pos σ t) v)
  have hB : w * phi (v - H) = w * gaussianPDFReal H 1 v := by
    rw [phi,gaussianPDFReal_sub,zero_add]
  refine le_trans ?_ hB.le
  exact (overlap_variational ha (mul_nonneg hw (phi_pos _).le) 0).trans
    (by rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,sub_zero,one_pow,mul_one])

theorem singlePenalty_nonneg (σ m z r t : ℝ) (i : Label) :
    0 ≤ singlePenalty σ m z r t i :=
  mul_nonneg (sq_nonneg _) (integral_nonneg (oneDimOverlap_nonneg σ m z t i))

theorem offered_integral_bound (σ m z r t : ℝ) (i : Label) :
    (∫⁻ y in offerSet σ z r t i, ENNReal.ofReal
      (overlapFactor (Cell.receiverWeight * outputDensity σ t y)
        (Cell.activationWeight * assignedMass σ m t i *
          (noiseLikelihood (y - plateauCenters σ z (observationScale t) i)).toReal) *
        ‖plateauCenters σ z (observationScale t) i - betaSlope σ t • y‖ ^ 2)) ≤
      ENNReal.ofReal (singlePenalty σ m z r t i) := by
  let c := plateauCenters σ z (observationScale t) i
  let w := Cell.activationWeight * assignedMass σ m t i
  have hw : 0 ≤ w := mul_nonneg Cell.activationWeight_pos.le measureReal_nonneg
  let K := fun y : Signal 4 => overlapFactor (Cell.receiverWeight * dilatedNoise (outputScale σ t) y)
    (w * (noiseLikelihood (y-c)).toReal)
  let L := offeredWidth σ z r t ^ 2
  have hl : 0 ≤ L := sq_nonneg _
  have hk (y : Signal 4) : 0 ≤ K y := by
    unfold K overlapFactor
    rw [← outputDensity_eq_dilated]
    have hh := outputDensity_nonneg σ t y
    have hb := Cell.receiverWeight_pos
    positivity
  have hh : (∫⁻ y, ENNReal.ofReal (K y)) ≤ ∫⁻ v, ENNReal.ofReal (oneDimOverlap σ m z t i v) :=
    overlap_projection_bound (outputScale_pos σ t) Cell.receiverWeight_pos hw
      (height σ (observationScale t) z) (signalDirection_unit i)
  calc
    _ ≤ ∫⁻ y in offerSet σ z r t i, ENNReal.ofReal L * ENNReal.ofReal (K y) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (offerSet_measurable σ z r t i)] with y hy
      rw [← ENNReal.ofReal_mul hl,outputDensity_eq_dilated, mul_comm L]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (offer_error_bound σ z r t i hy) (hk y))
    _ ≤ ∫⁻ y, ENNReal.ofReal L * ENNReal.ofReal (K y) := setLIntegral_le_lintegral _ _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,singlePenalty,
        ENNReal.ofReal_mul (sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal (oneDimOverlap_integrable _ _ _ _ _)
          (ae_of_all _ (oneDimOverlap_nonneg σ m z t i))]
      exact mul_le_mul_of_nonneg_left hh (by positivity)

#print axioms offered_integral_bound
end Journal.Receiver

