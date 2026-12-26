import Readout.TrackingBound

namespace Journal.Readout

open Journal.Gaussian Journal.Receiver Gaussian.Threshold MeasureTheory Set Matrix
open scoped BigOperators ComplexOrder ENNReal Matrix.Norms.Elementwise

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

/-- The affine posterior calculation required to remove the cross term. The
unconditional bound `witness_tracking_le` leaves the affine source integral intact. -/
def AffineTrackingIdentity (σ t : ℝ) : Prop :=
  ∀ y v : Signal 4,
    affineSourceTracking σ t y v = affineSourceTracking σ t y (betaSlope σ t • y) +
      ENNReal.ofReal (outputDensity σ t y * ‖v - betaSlope σ t • y‖ ^ 2)

noncomputable def affineBaselineTracking (σ t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, affineSourceTracking σ t y (betaSlope σ t • y)

private noncomputable def centralDensity (σ t : ℝ) (y : Signal 4) :=
  Cell.receiverWeight * outputDensity σ t y

private noncomputable def activeDensity (σ m z t : ℝ) (i : Label) (y : Signal 4) :=
  Cell.activationWeight * assignedMass σ m t i *
    (noiseLikelihood (y - plateauCenters σ z (observationScale t) i)).toReal

private noncomputable def centralLoss (σ m z t : ℝ) (i : Label) (y : Signal 4) : ℝ≥0∞ :=
  ENNReal.ofReal (centralDensity σ t y *
    ‖(readout σ m z t).action (some i) y - betaSlope σ t • y‖ ^ 2)

private theorem centralLoss_measurable (σ m z t : ℝ) (i : Label) : Measurable (centralLoss σ m z t i) := by
  unfold centralLoss centralDensity
  have hβ : Measurable (fun y : Signal 4 => betaSlope σ t • y) := by fun_prop
  have hm := ((readout σ m z t).measurable_action (some i)).sub hβ
  exact ((measurable_const.mul (outputDensity_meas σ t)).mul (hm.norm.pow_const 2)).ennreal_ofReal

private theorem receiverMarginal_total (σ z r t : ℝ) (y : Signal 4) :
    (∑ v : Outcome, receiverMarginal σ z r t y v) = 1 := by
  let s := (offers σ z r t).labels y
  unfold receiverMarginal
  change (∑ v : Outcome, ENNReal.ofReal (rho * bobEffect s v).trace.re) = 1
  have hnonneg (v : Outcome) : 0 ≤ (rho * bobEffect s v).trace.re :=
    bornPairing_nonneg rho_posDef.posSemidef (bobEffect_positive ((offers σ z r t).orthogonal y) v)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hnonneg v), ← Complex.re_sum, ← Matrix.trace_sum,
    ← Finset.mul_sum, bobEffect_total, mul_one, rho_trace]
  simp

private theorem affineBacking_split (σ m z r t : ℝ) (hAffine : AffineTrackingIdentity σ t) :
    affineTrackingBacking σ m z r t = affineBaselineTracking σ t +
      ∑ i : Label, ∫⁻ y in offerSet σ z r t i, centralLoss σ m z t i y := by
  classical
  let b (y : Signal 4) := affineSourceTracking σ t y (betaSlope σ t • y)
  let g (i : Label) := (offerSet σ z r t i).indicator (centralLoss σ m z t i)
  have hb : Measurable b := by
    have ha : Measurable (fun xy : Signal 4 × Signal 4 => affineSlope σ t • xy.1) := by fun_prop
    have hv : Measurable (fun xy : Signal 4 × Signal 4 => betaSlope σ t • xy.2) := by fun_prop
    exact (trackingTerm_measurable measurable_snd ha hv).lintegral_prod_left' (μ := sourceLaw 4 σ)
  have hg (i : Label) : Measurable (g i) :=
    (centralLoss_measurable σ m z t i).indicator (offerSet_measurable σ z r t i)
  have he (y : Signal 4) : (∑ v : Outcome, receiverMarginal σ z r t y v *
      affineSourceTracking σ t y ((readout σ m z t).action v y)) = b y + ∑ i : Label, g i y := by
    have he' : (∑ v : Outcome, receiverMarginal σ z r t y v *
        affineSourceTracking σ t y ((readout σ m z t).action v y)) =
        ∑ v : Outcome, receiverMarginal σ z r t y v * (b y + ENNReal.ofReal
          (outputDensity σ t y * ‖(readout σ m z t).action v y - betaSlope σ t • y‖ ^ 2)) :=
      Finset.sum_congr rfl (fun v _ => congrArg (receiverMarginal σ z r t y v * ·)
        (hAffine y ((readout σ m z t).action v y)))
    rw [he']
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, receiverMarginal_total, one_mul]
    congr 1
    rw [Fintype.sum_option]
    have he₀ : (readout σ m z t).action none y = betaSlope σ t • y := rfl
    rw [he₀]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, ENNReal.ofReal_zero, zero_add]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    let s := (offers σ z r t).labels y
    by_cases hi : y ∈ offerSet σ z r t i
    · have hm : receiverMarginal σ z r t y (some i) = ENNReal.ofReal Cell.receiverWeight :=
        congrArg ENNReal.ofReal (offered_marginal (s := s) (show i ∈ s from hi))
      rw [hm]
      simp only [g, indicator_of_mem hi, centralLoss, centralDensity, mul_assoc,
        ENNReal.ofReal_mul Cell.receiverWeight_pos.le]
    · have hm : receiverMarginal σ z r t y (some i) = 0 := by
        change ENNReal.ofReal (rho * bobEffect s (some i)).trace.re = 0
        simp [bob_unoffered (show i ∉ s from hi)]
      simp [hm, g, hi]
  unfold affineTrackingBacking
  simp_rw [he]
  rw [lintegral_add_left hb, lintegral_finsetSum _ (fun i _ => hg i)]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact lintegral_indicator (offerSet_measurable σ z r t i) (centralLoss σ m z t i)

/-- The completed-square penalty on the offered subset for one label. The
integral uses the restricted observation measure of `offerSet`. -/
noncomputable def offeredOverlap (σ m z r t : ℝ) (i : Label) : ℝ≥0∞ :=
  ∫⁻ y in offerSet σ z r t i, ENNReal.ofReal
    (overlapFactor (Cell.receiverWeight * outputDensity σ t y)
      (Cell.activationWeight * assignedMass σ m t i *
        (noiseLikelihood (y - plateauCenters σ z (observationScale t) i)).toReal) *
      ‖plateauCenters σ z (observationScale t) i - betaSlope σ t • y‖ ^ 2)

private theorem offered_completion (σ m z r t : ℝ) (i : Label) :
    (∫⁻ y in offerSet σ z r t i, centralLoss σ m z t i y) +
      ENNReal.ofReal (assignedMass σ m t i) * ENNReal.ofReal Cell.activationWeight *
        offeredIntegral σ m z r t i = offeredOverlap σ m z r t i := by
  let c := plateauCenters σ z (observationScale t) i
  let f := fun y => trackingTerm y c ((readout σ m z t).action (some i) y)
  let a := ENNReal.ofReal (assignedMass σ m t i) * ENNReal.ofReal Cell.activationWeight
  have hf : Measurable f := trackingTerm_measurable measurable_id measurable_const
    ((readout σ m z t).measurable_action (some i))
  change (∫⁻ y in offerSet σ z r t i, centralLoss σ m z t i y) +
      a * (∫⁻ y, (offerSet σ z r t i).indicator f y) = _
  rw [lintegral_indicator (offerSet_measurable σ z r t i), ← lintegral_const_mul a hf,
    ← lintegral_add_left (centralLoss_measurable σ m z t i)]
  apply lintegral_congr
  intro y
  have hmass : 0 ≤ assignedMass σ m t i := measureReal_nonneg
  have hn : noiseLikelihood (y - c) ≠ ⊤ := by unfold noiseLikelihood; exact ENNReal.ofReal_ne_top
  have hB : 0 ≤ activeDensity σ m z t i y := by
    unfold activeDensity
    exact mul_nonneg (mul_nonneg Cell.activationWeight_pos.le hmass) ENNReal.toReal_nonneg
  have hb : ENNReal.ofReal (activeDensity σ m z t i y) = a * noiseLikelihood (y - c) := by
    unfold activeDensity a
    rw [ENNReal.ofReal_mul (mul_nonneg Cell.activationWeight_pos.le hmass), ENNReal.ofReal_toReal hn,
      ENNReal.ofReal_mul Cell.activationWeight_pos.le, mul_comm (ENNReal.ofReal Cell.activationWeight)]
  have ha_loss : 0 ≤ centralDensity σ t y *
      ‖(readout σ m z t).action (some i) y - betaSlope σ t • y‖ ^ 2 :=
    mul_nonneg (mul_nonneg Cell.receiverWeight_pos.le (outputDensity_nonneg _ _ _)) (sq_nonneg _)
  change centralLoss σ m z t i y + a * f y = ENNReal.ofReal
    (overlapFactor (centralDensity σ t y) (activeDensity σ m z t i y) * ‖c - betaSlope σ t • y‖ ^ 2)
  unfold centralLoss f trackingTerm
  rw [← mul_assoc, ← hb, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add ha_loss (mul_nonneg hB (sq_nonneg _)),
    norm_sub_rev c]
  apply congrArg ENNReal.ofReal
  exact plateauReceiver_tracking (betaSlope σ t) (fun _ => height σ (observationScale t) z)
    (assignedMass σ m t) (outputDensity σ t) (outputDensity_meas σ t) (outputDensity_nonneg σ t)
    (fun _ => measureReal_nonneg) i y

/-- The final tracking bound after the affine posterior formula is available.
The square-completed overlap integrals remain on their offer sets. -/
theorem witness_tracking_le_offered_overlap (σ m z r t : ℝ) (hAffine : AffineTrackingIdentity σ t) :
    (∫⁻ q, ENNReal.ofReal (‖q.2.1 - q.2.2‖ ^ 2) ∂
      Journal.Gaussian.actualLaw σ (witness σ m z t (nearestRule σ z r t)).toNonSignaling) ≤
    affineBaselineTracking σ t + (∑ i : Label, offeredOverlap σ m z r t i) + missPenalty σ m z r t := by
  have h := witness_tracking_le σ m z r t
  rw [affineBacking_split σ m z r t hAffine, add_assoc (affineBaselineTracking σ t), offeredTracking,
    ← Finset.sum_add_distrib] at h
  simp_rw [offered_completion] at h
  exact h

theorem offerSet_dist_lt {σ z r t : ℝ} {i : Label} {y : Signal 4}
    (hy : y ∈ offerSet σ z r t i) :
    dist y (plateauCenters σ z (observationScale t) i) < r * observationScale t :=
  nearestOffers_inside (plateauCenters σ z (observationScale t)) (r * observationScale t) hy

#print axioms witness_tracking_le_offered_overlap
#print axioms offerSet_dist_lt

end Journal.Readout
