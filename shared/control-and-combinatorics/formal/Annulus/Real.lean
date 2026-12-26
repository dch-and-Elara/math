import Annulus.Comparison
import Coarse.Estimate
import Gaussian.UniformComparison

namespace Journal.Annulus

open Journal.Gaussian Journal.Comparison Journal.ComparisonBound Journal.Coarse
  Journal.Localization Journal.Window MeasureTheory
open scoped ENNReal

variable {d : ℕ}

set_option maxHeartbeats 500000 in
theorem centralReceiverSquare_toReal_eq_referenceIntegral (σ B r : ℝ) (p : NonSignalingPolicy d)
    (hcap : ReceiverBound p B) {W : Set (Signal d)} (hW : MeasurableSet W)
    (hr : ∀ y ∈ W, ‖y‖ ≤ r) :
    (centralReceiverSquare p W).toReal =
      ∫ s in observationWindow W, ‖s.2.2‖ ^ 2 ∂zeroLaw σ p := by
  let μ := (zeroLaw σ p).restrict (observationWindow W)
  let : IsProbabilityMeasure (zeroLaw σ p) := law_probability σ p (measurable_affineAction 0)
  have hac : zeroLaw σ p ≪ Comparison.staticLaw σ p := withDensity_absolutelyContinuous _ _
  have hB : ∀ᵐ s ∂μ, ‖s.2.2 - s.1.2‖ ≤ B := ae_restrict_of_ae (hac.ae_le (hcap.static σ))
  have hw : ∀ᵐ s ∂μ, s.1.2 ∈ W := ae_restrict_mem (measurableSet_observationWindow hW)
  have hi : Integrable (fun s : Transcript d => ‖s.2.2‖ ^ 2) μ := by
    refine (integrable_const ((B + r) ^ 2)).mono' (by fun_prop) ?_
    filter_upwards [hB,hw] with s hs hy
    have hnorm := norm_add_le (s.2.2 - s.1.2) s.1.2
    rw [sub_add_cancel] at hnorm
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans (add_le_add hs (hr _ hy))) 2
  rw [centralReceiverSquare_eq_reference σ p hW,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

set_option maxHeartbeats 750000 in
/-- Real-valued annulus comparison. The central term is the Gaussian
integral of the full static receiver square. The exceptional sender mass
is charged only in the additive error. -/
theorem centralReceiverSquare_toReal_le_tracking (σ a β h z B r lam : ℝ) (p : NonSignalingPolicy d)
    (hh : 0 ≤ h) (hz : 0 ≤ z) (hlam : 0 < lam) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hcap : ReceiverBound p B) {W : Set (Signal d)} (hW : MeasurableSet W)
    (hr₀ : 0 ≤ r) (hr : ∀ y ∈ W, ‖y‖ ≤ r) :
    likelihoodFactor r (2 * z) * (centralReceiverSquare p W).toReal ≤
      (1 + lam) * keptTrackingSquare σ a β h p + (sourceLaw d 1).real W *
        ((B + r) ^ 2 * (senderLaw σ p).real (smallSender a h z)ᶜ +
          2 * (1 + lam⁻¹) * (keptSenderSquare σ a h p + β ^ 2 * r ^ 2)) := by
  let J := likelihoodFactor r (2 * z)
  let T := keptTrackingSquare σ a β h p
  let S := keptSenderSquare σ a h p
  let M := (sourceLaw d 1).real W
  let q := (senderLaw σ p).real (smallSender a h z)ᶜ
  let L := 1 + lam
  let C := 2 * (1 + lam⁻¹)
  let U := (B + r) ^ 2
  let v := β ^ 2 * r ^ 2
  have hB := hcap.static σ
  have hR := (receiverOffset_moments_of_static_bound σ a β h B p hh hB).1
  have hT : retainedTracking σ a β h p = ENNReal.ofReal T := retainedTracking_eq_integral σ a β h p hh hR
  have hS : senderEnergy σ a h p = ENNReal.ofReal S := senderEnergy_eq_integral σ a h p hh
  have hM : sourceLaw d 1 W = ENNReal.ofReal M := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hq : senderLaw σ p (smallSender a h z)ᶜ = ENNReal.ofReal q :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hT₀ : 0 ≤ T := integral_nonneg (fun _ => sq_nonneg _)
  have hS₀ : 0 ≤ S := integral_nonneg (fun _ => sq_nonneg _)
  have hM₀ : 0 ≤ M := measureReal_nonneg
  have hq₀ : 0 ≤ q := measureReal_nonneg
  have hL : 0 ≤ L := by unfold L; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hJ : 0 ≤ J := (likelihoodFactor_pos r (2 * z)).le
  have h := centralReceiverSquare_le_tracking σ a β h z B r lam p hz hlam hb hb' hB hW hr₀ hr
  rw [hT, hS, hM, hq] at h
  change ENNReal.ofReal J * centralReceiverSquare p W ≤
    ENNReal.ofReal L * ENNReal.ofReal T + ENNReal.ofReal M *
      (ENNReal.ofReal U * ENNReal.ofReal q + ENNReal.ofReal C * (ENNReal.ofReal S + ENNReal.ofReal v)) at h
  have he : ENNReal.ofReal (L * T + M * (U * q + C * (S + v))) =
      ENNReal.ofReal L * ENNReal.ofReal T + ENNReal.ofReal M *
        (ENNReal.ofReal U * ENNReal.ofReal q + ENNReal.ofReal C * (ENNReal.ofReal S + ENNReal.ofReal v)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hL, ENNReal.ofReal_mul hM₀,
      ENNReal.ofReal_add (mul_nonneg hU hq₀) (by positivity), ENNReal.ofReal_mul hU, ENNReal.ofReal_mul hC,
      ENNReal.ofReal_add hS₀ hv]
  rw [← he] at h
  have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hJ, ENNReal.toReal_ofReal (by positivity)] at hi
  exact hi

/-- The same comparison with the relative factor on the central term and
unit coefficient on the retained tracking cost. -/
theorem centralReceiverSquare_toReal_le_keptTracking (σ a β h z B r lam : ℝ) (p : NonSignalingPolicy d)
    (hh : 0 ≤ h) (hz : 0 ≤ z) (hlam : 0 < lam) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hcap : ReceiverBound p B) {W : Set (Signal d)} (hW : MeasurableSet W)
    (hr₀ : 0 ≤ r) (hr : ∀ y ∈ W, ‖y‖ ≤ r) :
    (likelihoodFactor r (2 * z) / (1 + lam)) * (centralReceiverSquare p W).toReal ≤
      keptTrackingSquare σ a β h p + (sourceLaw d 1).real W *
        ((B + r) ^ 2 * (senderLaw σ p).real (smallSender a h z)ᶜ +
          2 * (1 + lam⁻¹) * (keptSenderSquare σ a h p + β ^ 2 * r ^ 2)) := by
  have hi := centralReceiverSquare_toReal_le_tracking σ a β h z B r lam p hh hz hlam hb hb' hcap hW hr₀ hr
  let E := (sourceLaw d 1).real W *
    ((B + r) ^ 2 * (senderLaw σ p).real (smallSender a h z)ᶜ +
      2 * (1 + lam⁻¹) * (keptSenderSquare σ a h p + β ^ 2 * r ^ 2))
  have hq : 0 ≤ (senderLaw σ p).real (smallSender a h z)ᶜ := measureReal_nonneg
  have hm : 0 ≤ (sourceLaw d 1).real W := measureReal_nonneg
  have hS : 0 ≤ keptSenderSquare σ a h p := integral_nonneg (fun _ => sq_nonneg _)
  have hE : 0 ≤ E := by unfold E; positivity
  change _ ≤ keptTrackingSquare σ a β h p + E
  rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 1 + lam by positivity)]
  change _ ≤ (1 + lam) * keptTrackingSquare σ a β h p + E at hi
  nlinarith only [hi, mul_nonneg hlam.le hE]

/-- The additive error may use the Gaussian mass of the full annulus,
uniformly over every measurable window inside it. -/
theorem centralReceiverSquare_toReal_annulus (σ a β h z B R c₁ c₂ lam : ℝ) (p : NonSignalingPolicy d)
    (hh : 0 ≤ h) (hz : 0 ≤ z) (hlam : 0 < lam) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hcap : ReceiverBound p B) (hR : 0 ≤ R) (hc₂ : 0 ≤ c₂)
    {W : Set (Signal d)} (hW : MeasurableSet W) (hWA : W ⊆ radialAnnulus d R c₁ c₂) :
    (likelihoodFactor (c₂ * R) (2 * z) / (1 + lam)) * (centralReceiverSquare p W).toReal ≤
      keptTrackingSquare σ a β h p + (sourceLaw d 1).real (radialAnnulus d R c₁ c₂) *
        ((B + c₂ * R) ^ 2 * (senderLaw σ p).real (smallSender a h z)ᶜ +
          2 * (1 + lam⁻¹) * (keptSenderSquare σ a h p + β ^ 2 * (c₂ * R) ^ 2)) := by
  have hi := centralReceiverSquare_toReal_le_keptTracking σ a β h z B (c₂ * R) lam p hh hz hlam hb hb' hcap
    hW (mul_nonneg hc₂ hR) (fun y hy => (hWA hy).2)
  have hq : 0 ≤ (senderLaw σ p).real (smallSender a h z)ᶜ := measureReal_nonneg
  have hS : 0 ≤ keptSenderSquare σ a h p := integral_nonneg (fun _ => sq_nonneg _)
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (measureReal_mono hWA) (by positivity)))

#print axioms centralReceiverSquare_toReal_eq_referenceIntegral
#print axioms centralReceiverSquare_toReal_le_tracking
#print axioms centralReceiverSquare_toReal_le_keptTracking
#print axioms centralReceiverSquare_toReal_annulus

end Journal.Annulus
