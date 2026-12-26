import Gaussian.MissPenalty

namespace Journal.Readout

open Journal.Gaussian Journal.Receiver Gaussian.Threshold MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

noncomputable def sender (σ m z t : ℝ) : Sender 4 :=
  selectedSender σ m z (observationScale t) (affineSlope σ t)

noncomputable def offers (σ z r t : ℝ) : OfferSchedule (Signal 4) :=
  nearestOffers (plateauCenters σ z (observationScale t)) (r * observationScale t)

def offerSet (σ z r t : ℝ) (i : Label) : Set (Signal 4) :=
  {y | i ∈ (offers σ z r t).labels y}

theorem offerSet_measurable (σ z r t : ℝ) (i : Label) : MeasurableSet (offerSet σ z r t i) :=
  (offers σ z r t).measurable_labels (measurableSet_mem_finset i)

theorem trackingTerm_measurable {d : ℕ} {X : Type*} [MeasurableSpace X]
    {y u v : X → Signal d} (hy : Measurable y) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => trackingTerm (y x) (u x) (v x)) :=
  ((noiseLikelihood_measurable d).comp (hy.sub hu)).mul ((hu.sub hv).norm.pow_const 2).ennreal_ofReal

/-- The receiver loss density on the active branch of label `i`, at one observation. -/
noncomputable def activeRate (σ m z r t : ℝ) (i : Label) (y : Signal 4) : ℝ≥0∞ :=
  ∑ v : Outcome,
    ENNReal.ofReal (bornWeight (some i) ((offers σ z r t).labels y) (some i) v) *
      trackingTerm y (plateauCenters σ z (observationScale t) i) ((readout σ m z t).action v y)

theorem activeRate_measurable (σ m z r t : ℝ) (i : Label) : Measurable (activeRate σ m z r t i) := by
  unfold activeRate
  refine Finset.measurable_fun_sum _ (fun v _ => ?_)
  have hb : Measurable (fun y => bornWeight (some i) ((offers σ z r t).labels y) (some i) v) :=
    (measurable_of_countable (fun s => bornWeight (some i) s (some i) v)).comp
      (offers σ z r t).measurable_labels
  exact hb.ennreal_ofReal.mul (trackingTerm_measurable measurable_id measurable_const
    ((readout σ m z t).measurable_action v))

private noncomputable def sourceSet (σ m t : ℝ) (i : Label) : Set (Signal 4) :=
  assigned signalDirection σ (fun _ => m) (observationScale t) i

private theorem sourceSet_measurable (σ m t : ℝ) (i : Label) : MeasurableSet (sourceSet σ m t i) :=
  assigned_measurable ..

theorem activeTrackingAt_eq (σ m z r t : ℝ) (x y : Signal 4) :
    activeTrackingAt (sender σ m z t) (offers σ z r t) (readout σ m z t) x y =
      ∑ i : Label, (sourceSet σ m t i).indicator (fun _ => activeRate σ m z r t i y) x := by
  classical
  unfold activeTrackingAt
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hm : (sender σ m z t).mode x = some i ↔ x ∈ sourceSet σ m t i :=
    sourceMode_iff σ m (observationScale t) x i
  have ha : (sender σ m z t).action (some i) x = plateauCenters σ z (observationScale t) i := rfl
  by_cases hi : x ∈ sourceSet σ m t i
  · rw [indicator_of_mem hi, activeRate, ha, hm.mpr hi]
  · rw [indicator_of_notMem hi]
    have hne : (sender σ m z t).mode x ≠ some i := fun h => hi (hm.mp h)
    simp [bornWeight, alice_active_if, hne]

theorem activeTrackingAt_joint_measurable (σ m z r t : ℝ) :
    Measurable (fun xy : Signal 4 × Signal 4 =>
      activeTrackingAt (sender σ m z t) (offers σ z r t) (readout σ m z t) xy.1 xy.2) := by
  simp_rw [activeTrackingAt_eq]
  refine Finset.measurable_fun_sum _ (fun i _ => ?_)
  have hmeas : MeasurableSet (Prod.fst ⁻¹' sourceSet σ m t i : Set (Signal 4 × Signal 4)) :=
    measurable_fst (sourceSet_measurable σ m t i)
  have he (xy : Signal 4 × Signal 4) :
      (sourceSet σ m t i).indicator (fun _ => activeRate σ m z r t i xy.2) xy.1 =
      (Prod.fst ⁻¹' sourceSet σ m t i).indicator (fun p : Signal 4 × Signal 4 =>
        activeRate σ m z r t i p.2) xy := by
    by_cases hx : xy.1 ∈ sourceSet σ m t i <;> simp [hx]
  simp_rw [he]
  exact ((activeRate_measurable σ m z r t i).comp measurable_snd).indicator hmeas

/-- Integrating the source input replaces each active branch's region indicator
by the mass of precisely that assigned region. -/
theorem activeTracking_source_integral (σ m z r t : ℝ) (y : Signal 4) :
    (∫⁻ x, activeTrackingAt (sender σ m z t) (offers σ z r t) (readout σ m z t) x y ∂sourceLaw 4 σ) =
      ∑ i : Label, ENNReal.ofReal (assignedMass σ m t i) * activeRate σ m z r t i y := by
  simp_rw [activeTrackingAt_eq]
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (sourceSet_measurable σ m t i))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [lintegral_indicator_const (sourceSet_measurable σ m t i)]
  have hm : ENNReal.ofReal (assignedMass σ m t i) = sourceLaw 4 σ (sourceSet σ m t i) :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [hm, mul_comm]

theorem activeRate_offered (σ m z r t : ℝ) (i : Label) (y : Signal 4)
    (hi : y ∈ offerSet σ z r t i) :
    activeRate σ m z r t i y = ENNReal.ofReal Cell.activationWeight *
      trackingTerm y (plateauCenters σ z (observationScale t) i) ((readout σ m z t).action (some i) y) := by
  change i ∈ (offers σ z r t).labels y at hi
  rw [activeRate, Finset.sum_eq_single (some i)]
  · rw [match_probability hi]
  · intro v _ hv
    rw [active_other_probability ((offers σ z r t).orthogonal y) hi hv, ENNReal.ofReal_zero, zero_mul]
  · simp

private theorem miss_iff (σ z r t : ℝ) (i : Label) (y : Signal 4) :
    y - plateauCenters σ z (observationScale t) i ∈ missEvent σ z r (observationScale t) i ↔
      y ∉ offerSet σ z r t i := by
  change i ∉ (offers σ z r t).labels (plateauCenters σ z (observationScale t) i +
    (y - plateauCenters σ z (observationScale t) i)) ↔ _
  rw [show plateauCenters σ z (observationScale t) i + (y - plateauCenters σ z (observationScale t) i) = y by abel]
  rfl

theorem activeRate_le_square (σ m z r t : ℝ) (i : Label) (y : Signal 4) :
    activeRate σ m z r t i y ≤ ENNReal.ofReal Cell.activationWeight *
      (noiseLikelihood (y - plateauCenters σ z (observationScale t) i) *
       ENNReal.ofReal (missBound (height σ (observationScale t) z)
         (y - plateauCenters σ z (observationScale t) i))) := by
  let c := plateauCenters σ z (observationScale t) i
  let H := height σ (observationScale t) z
  let s := (offers σ z r t).labels y
  have hs := (offers σ z r t).orthogonal y
  let b (v : Outcome) := bornWeight (some i) s (some i) v
  let D := noiseLikelihood (y - c) * ENNReal.ofReal (missBound H (y - c))
  have hsum : ∑ v : Outcome, ENNReal.ofReal (b v) = ENNReal.ofReal Cell.activationWeight := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => bornWeight_nonneg hs (some i) (some i) v)]
    exact congrArg ENNReal.ofReal (active_probability s i)
  change (∑ v : Outcome, ENNReal.ofReal (b v) * trackingTerm y c ((readout σ m z t).action v y)) ≤
    ENNReal.ofReal Cell.activationWeight * D
  rw [← hsum, Finset.sum_mul]
  refine Finset.sum_le_sum (fun v _ => ?_)
  have hsq := readout_square σ m z t i v (y - c)
  change ‖c - (readout σ m z t).action v (c + (y - c))‖ ^ 2 ≤ missBound H (y - c) at hsq
  rw [show c + (y - c) = y by abel] at hsq
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hsq) zero_le) zero_le

noncomputable def offeredIntegral (σ m z r t : ℝ) (i : Label) : ℝ≥0∞ :=
  ∫⁻ y, (offerSet σ z r t i).indicator
    (fun y => trackingTerm y (plateauCenters σ z (observationScale t) i)
      ((readout σ m z t).action (some i) y)) y

/-- Exact activation on an offered label and the pointwise square bound on a
miss give the two integrals for a single label. -/
theorem activeRate_integral_le (σ m z r t : ℝ) (i : Label) :
    (∫⁻ y, activeRate σ m z r t i y) ≤ ENNReal.ofReal Cell.activationWeight *
      (offeredIntegral σ m z r t i + missIntegral σ z r (observationScale t) i) := by
  classical
  let c := plateauCenters σ z (observationScale t) i
  let H := height σ (observationScale t) z
  let f := (offerSet σ z r t i).indicator (fun y => trackingTerm y c ((readout σ m z t).action (some i) y))
  let g := fun y : Signal 4 => noiseLikelihood (y - c) *
    (missEvent σ z r (observationScale t) i).indicator (fun n => ENNReal.ofReal (missBound H n)) (y - c)
  have hf : Measurable f := (trackingTerm_measurable measurable_id measurable_const
    ((readout σ m z t).measurable_action (some i))).indicator (offerSet_measurable σ z r t i)
  have hg : Measurable g := by
    unfold g
    have hm : Measurable (fun n : Signal 4 => ENNReal.ofReal (missBound H n)) := by unfold missBound; fun_prop
    exact ((noiseLikelihood_measurable 4).mul (hm.indicator (missEvent_measurable σ z r _ i))).comp
      (measurable_id.sub measurable_const)
  change (∫⁻ y, activeRate σ m z r t i y) ≤ ENNReal.ofReal Cell.activationWeight *
    ((∫⁻ y, f y) + (∫⁻ y, g y))
  have hfg : Measurable (fun y => f y + g y) := hf.add hg
  rw [← lintegral_add_left hf, ← lintegral_const_mul _ hfg]
  apply lintegral_mono
  intro y
  by_cases h : y ∈ offerSet σ z r t i
  · have hn := mt (miss_iff σ z r t i y).mp (not_not_intro h)
    rw [activeRate_offered σ m z r t i y h]
    simp [f, g, c, h, hn]
  · have hm := (miss_iff σ z r t i y).mpr h
    simpa [f, g, c, H, h, hm] using activeRate_le_square σ m z r t i y

#print axioms activeTracking_source_integral
#print axioms activeRate_integral_le

end Journal.Readout
