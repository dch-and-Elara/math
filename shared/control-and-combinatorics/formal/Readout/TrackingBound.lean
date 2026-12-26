import Readout.Active

namespace Journal.Readout

open Journal.Gaussian Journal.Receiver MeasureTheory Set Matrix
open scoped BigOperators ENNReal Matrix.Norms.Elementwise

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The affine-sender tracking density at observation `y` with receiver action `v`,
after integrating the source input against the actual source law. -/
noncomputable def affineSourceTracking (σ t : ℝ) (y v : Signal 4) : ℝ≥0∞ :=
  ∫⁻ x, trackingTerm y (affineSlope σ t • x) v ∂sourceLaw 4 σ

noncomputable def receiverMarginal (σ z r t : ℝ) (y : Signal 4) (v : Outcome) : ℝ≥0∞ :=
  ENNReal.ofReal (rho * bobEffect ((offers σ z r t).labels y) v).trace.re

theorem receiverMarginal_measurable (σ z r t : ℝ) (v : Outcome) :
    Measurable (fun y => receiverMarginal σ z r t y v) :=
  (measurable_of_countable (fun s => ENNReal.ofReal (rho * bobEffect s v).trace.re)).comp
    (offers σ z r t).measurable_labels

/-- The full receiver marginal evaluated under the affine encoder. All dependence
on the source input is confined to `affineSourceTracking`. -/
noncomputable def affineTrackingBacking (σ m z r t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ∑ v : Outcome, receiverMarginal σ z r t y v *
    affineSourceTracking σ t y ((readout σ m z t).action v y)

/-- Matched-activation loss, with the actual source mass of each assigned cell. -/
noncomputable def offeredTracking (σ m z r t : ℝ) : ℝ≥0∞ :=
  ∑ i : Label, ENNReal.ofReal (assignedMass σ m t i) * ENNReal.ofReal Cell.activationWeight *
    offeredIntegral σ m z r t i

private theorem marginalTrackingAt_joint_measurable (σ m z r t : ℝ) :
    Measurable (fun xy : Signal 4 × Signal 4 =>
      marginalTrackingAt (sender σ m z t) (offers σ z r t) (readout σ m z t) xy.1 xy.2) := by
  change Measurable (fun xy : Signal 4 × Signal 4 => ∑ v : Outcome,
    receiverMarginal σ z r t xy.2 v *
      trackingTerm xy.2 (affineSlope σ t • xy.1) ((readout σ m z t).action v xy.2))
  refine Finset.measurable_fun_sum _ (fun v _ => ?_)
  have ha : Measurable (fun xy : Signal 4 × Signal 4 => affineSlope σ t • xy.1) := by fun_prop
  exact ((receiverMarginal_measurable σ z r t v).comp measurable_snd).mul
    (trackingTerm_measurable measurable_snd ha ((readout σ m z t).measurable_action v |>.comp measurable_snd))

private theorem marginalTracking_source_integral (σ m z r t : ℝ) (y : Signal 4) :
    (∫⁻ x, marginalTrackingAt (sender σ m z t) (offers σ z r t) (readout σ m z t) x y ∂sourceLaw 4 σ) =
    ∑ v : Outcome, receiverMarginal σ z r t y v *
      affineSourceTracking σ t y ((readout σ m z t).action v y) := by
  change (∫⁻ x, ∑ v : Outcome, receiverMarginal σ z r t y v *
      trackingTerm y (affineSlope σ t • x) ((readout σ m z t).action v y) ∂sourceLaw 4 σ) = _
  have ha : Measurable (fun x : Signal 4 => affineSlope σ t • x) := by fun_prop
  have hm (v : Outcome) : Measurable (fun x : Signal 4 =>
      trackingTerm y (affineSlope σ t • x) ((readout σ m z t).action v y)) :=
    trackingTerm_measurable measurable_const ha measurable_const
  have hmeas (v : Outcome) : Measurable (fun x : Signal 4 => receiverMarginal σ z r t y v *
      trackingTerm y (affineSlope σ t • x) ((readout σ m z t).action v y)) := measurable_const.mul (hm v)
  rw [lintegral_finsetSum _ (fun v _ => hmeas v)]
  exact Finset.sum_congr rfl (fun v _ => lintegral_const_mul (receiverMarginal σ z r t y v) (hm v))

/-- The active tracking integrated over both coordinates is bounded by the
120 matched terms and `Gaussian.MissPenalty`'s identical 120 missed terms. -/
theorem activeTracking_after_source_le (σ m z r t : ℝ) :
    (∫⁻ y, ∫⁻ x, activeTrackingAt (sender σ m z t) (offers σ z r t) (readout σ m z t) x y
      ∂sourceLaw 4 σ) ≤ offeredTracking σ m z r t + missPenalty σ m z r t := by
  simp_rw [activeTracking_source_integral]
  have hmeas (i : Label) : Measurable (fun y =>
    ENNReal.ofReal (assignedMass σ m t i) * activeRate σ m z r t i y) :=
    measurable_const.mul (activeRate_measurable σ m z r t i)
  rw [lintegral_finsetSum _ (fun i _ => hmeas i)]
  simp_rw [lintegral_const_mul (ENNReal.ofReal (assignedMass σ m t _)) (activeRate_measurable σ m z r t _)]
  unfold offeredTracking missPenalty
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  simpa only [mul_add, mul_assoc] using mul_le_mul_of_nonneg_left
    (activeRate_integral_le σ m z r t i) (zero_le : 0 ≤ ENNReal.ofReal (assignedMass σ m t i))

/-- Nonnegative source-integrated tracking bound for the concrete nearest-first
Gaussian witness. This theorem needs no affine density or posterior formula. -/
theorem witness_tracking_le (σ m z r t : ℝ) :
    (∫⁻ q, ENNReal.ofReal (‖q.2.1 - q.2.2‖ ^ 2) ∂
      Journal.Gaussian.actualLaw σ (witness σ m z t (nearestRule σ z r t)).toNonSignaling) ≤
    affineTrackingBacking σ m z r t + offeredTracking σ m z r t + missPenalty σ m z r t := by
  let p := sender σ m z t
  let o := offers σ z r t
  let q := readout σ m z t
  let M := marginalTrackingAt p o q
  let A := activeTrackingAt p o q
  have hM : Measurable (fun xy : Signal 4 × Signal 4 => M xy.1 xy.2) :=
    marginalTrackingAt_joint_measurable σ m z r t
  have hA : Measurable (fun xy : Signal 4 × Signal 4 => A xy.1 xy.2) :=
    activeTrackingAt_joint_measurable σ m z r t
  have hswap : (∫⁻ x, ∫⁻ y, (M x y + A x y) ∂volume ∂sourceLaw 4 σ) =
      ∫⁻ y, ∫⁻ x, (M x y + A x y) ∂sourceLaw 4 σ :=
    lintegral_lintegral_swap (hM.add hA).aemeasurable
  have hsplit (y : Signal 4) : (∫⁻ x, (M x y + A x y) ∂sourceLaw 4 σ) =
      (∫⁻ x, M x y ∂sourceLaw 4 σ) + ∫⁻ x, A x y ∂sourceLaw 4 σ :=
    lintegral_add_left (hM.comp (measurable_id.prodMk measurable_const)) _
  have h := actualTracking_le_marginal_add_active σ p o q
  change (∫⁻ s, ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2) ∂
      Journal.Gaussian.actualLaw σ (witness σ m z t (nearestRule σ z r t)).toNonSignaling) ≤
    (∫⁻ x, ∫⁻ y, (M x y + A x y) ∂volume ∂sourceLaw 4 σ) at h
  rw [hswap] at h
  simp_rw [hsplit] at h
  rw [lintegral_add_left (hM.lintegral_prod_left' (μ := sourceLaw 4 σ))] at h
  have hback : (∫⁻ y, ∫⁻ x, M x y ∂sourceLaw 4 σ) = affineTrackingBacking σ m z r t :=
    lintegral_congr (marginalTracking_source_integral σ m z r t)
  rw [hback] at h
  exact h.trans (by rw [add_assoc]; exact add_le_add le_rfl (activeTracking_after_source_le σ m z r t))

#print axioms activeTracking_after_source_le
#print axioms witness_tracking_le

end Journal.Readout
