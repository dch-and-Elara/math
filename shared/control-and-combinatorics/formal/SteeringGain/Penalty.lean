import SteeringGain.Retained
import ClassicalAchieve.Penalty

namespace Journal.SteeringGain

open Journal.Gaussian Journal.GeneralSteering Journal.GeneralRate Gaussian.Threshold
open Gaussian.Achieve Journal.Receiver Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable {d n N : ℕ}

def scalarOverlap (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (t : ℝ) (i : Fin N) (v : ℝ) : ℝ :=
  overlapFactor (offerWeight D i * scalarDensity (outputScale σ t) v)
    (activationWeight D i * assignedMass e σ m t i *
      phi (v - height σ (observationScale t) (z i)))

def singlePenalty (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) (i : Fin N) : ℝ :=
  offeredWidth σ (z i) r t ^ 2 * ∫ v, scalarOverlap D e σ m z t i v

theorem scalarOverlap_nonneg (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (t : ℝ) (i : Fin N) (v : ℝ) :
    0 ≤ scalarOverlap D e σ m z t i v := by
  have ha := mul_nonneg (offer_nonneg D i) (scalarDensity_pos (outputScale_pos σ t) v).le
  have hb := mul_nonneg (mul_nonneg (activation_nonneg D i) (assignedMass_nonneg e σ m t i))
    (phi_pos (v - height σ (observationScale t) (z i))).le
  exact div_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)

theorem scalarOverlap_integrable (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (t : ℝ) (i : Fin N) (hβ : 0 < offerWeight D i) :
    Integrable (scalarOverlap D e σ m z t i) := by
  let H := height σ (observationScale t) (z i)
  let w := activationWeight D i * assignedMass e σ m t i
  have hw : 0 ≤ w := mul_nonneg (activation_nonneg D i) (assignedMass_nonneg e σ m t i)
  have ha : Measurable (fun v => offerWeight D i * scalarDensity (outputScale σ t) v) :=
    measurable_const.mul (measurable_const.mul
      ((measurable_gaussianPDFReal 0 1).comp (measurable_id.div measurable_const)))
  have hb : Measurable (fun v => w * phi (v - H)) :=
    measurable_const.mul ((measurable_gaussianPDFReal 0 1).comp (measurable_id.sub measurable_const))
  have h : Measurable (scalarOverlap D e σ m z t i) := (ha.mul hb).div (ha.add hb)
  apply ((integrable_gaussianPDFReal H 1).const_mul w).mono' h.aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (scalarOverlap_nonneg D e σ m z t i v)]
  have hA := mul_pos hβ (scalarDensity_pos (outputScale_pos σ t) v)
  have hB : w * phi (v - H) = w * gaussianPDFReal H 1 v := by
    rw [phi, gaussianPDFReal_sub, zero_add]
  refine le_trans ?_ hB.le
  exact (overlap_variational hA (mul_nonneg hw (phi_pos (v - H)).le) 0).trans
    (by rw [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, sub_zero, one_pow, mul_one])

theorem singlePenalty_nonneg (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) (i : Fin N) :
    0 ≤ singlePenalty D e σ m z r t i :=
  mul_nonneg (sq_nonneg _) (integral_nonneg (scalarOverlap_nonneg D e σ m z t i))

set_option maxHeartbeats 900000 in
private theorem offer_width_bound (D : SteeringData n N) (e : Fin N → Signal d)
    (he : ∀ i, ‖e i‖ = 1) (σ : ℝ) (z : Fin N → ℝ) (r t : ℝ) (i : Fin N)
    {y : Signal d} (hy : y ∈ offerSet D e σ z r t i) :
    ‖centers e σ z (observationScale t) i - ClassicalAchieve.baseAction σ t y‖ ^ 2 ≤
      offeredWidth σ (z i) r t ^ 2 := by
  let R := observationScale t
  let c := centers e σ z R i
  have hc : ‖c‖ = |height σ R (z i)| := by
    change ‖height σ R (z i) • e i‖ = _
    rw [norm_smul, Real.norm_eq_abs, he i, mul_one]
  have hmem : i ∈ (nearestOffers D (centers e σ z R) (r * R)).labels y := hy
  have hdist : dist y c < r * R :=
    GeneralSteering.nearestOffers_inside D (centers e σ z R) (r * R) hmem
  have hn : ‖y‖ ≤ |height σ R (z i)| + r * R := by
    rw [dist_eq_norm] at hdist
    linarith [norm_le_norm_sub_add y c]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  change ‖c‖ + ‖betaSlope σ t • y‖ ≤ _
  rw [hc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (betaSlope_nonneg _ _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (betaSlope_nonneg _ _))

/-- Projection along the label direction bounds its physical crossover
integral by a scalar overlap with its two different Born weights. -/
theorem offeredOverlap_le (D : SteeringData n N) (e : Fin N → Signal d)
    (he : ∀ i, ‖e i‖ = 1) (σ : ℝ) (m z : Fin N → ℝ) (r t : ℝ) (i : Fin N)
    (hβ : 0 < offerWeight D i) :
    offeredOverlap D e σ m z r t i ≤ ENNReal.ofReal (singlePenalty D e σ m z r t i) := by
  let K (y : Signal d) := overlapFactor (centralDensity D σ t i y) (activeDensity D e σ m z t i y)
  let L := offeredWidth σ (z i) r t ^ 2
  have hL : 0 ≤ L := sq_nonneg _
  have hK (y : Signal d) : 0 ≤ K y :=
    div_nonneg (mul_nonneg (centralDensity_nonneg D σ t i y) (activeDensity_nonneg D e σ m z t i y))
      (add_nonneg (centralDensity_nonneg D σ t i y) (activeDensity_nonneg D e σ m z t i y))
  have hback (y : Signal d) :
      GeneralRate.backing σ t y = dilatedNoise (outputScale σ t) y :=
    ClassicalAchieve.backing_eq_dilated σ t y
  have hproj : (∫⁻ y, ENNReal.ofReal (K y)) ≤
      ∫⁻ v, ENNReal.ofReal (scalarOverlap D e σ m z t i v) := by
    simp only [K, centralDensity, hback]
    simpa only [activeDensity, centers, scalarOverlap, phi] using
      overlap_projection_bound (outputScale_pos σ t) hβ
        (mul_nonneg (activation_nonneg D i) (assignedMass_nonneg e σ m t i))
        (height σ (observationScale t) (z i)) (he i)
  calc
    _ ≤ ∫⁻ y in offerSet D e σ z r t i, ENNReal.ofReal L * ENNReal.ofReal (K y) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (offerSet_measurable D e σ z r t i)] with y hy
      rw [← ENNReal.ofReal_mul hL, mul_comm L]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (offer_width_bound D e he σ z r t i hy) (hK y))
    _ ≤ ∫⁻ y, ENNReal.ofReal L * ENNReal.ofReal (K y) := setLIntegral_le_lintegral _ _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, singlePenalty,
        ENNReal.ofReal_mul (sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal (scalarOverlap_integrable D e σ m z t i hβ)
          (ae_of_all _ (scalarOverlap_nonneg D e σ m z t i))]
      exact mul_le_mul_of_nonneg_left hproj (by positivity)

def penaltyLimit (σ w β m z : ℝ) : ℝ :=
  crossoverConstant σ * Real.exp
    ((1 - crossoverPower σ) * Real.log β +
      crossoverPower σ * Real.log (w * m) - crossoverPower σ * z)

/-- Crossover limit with independent activation and offer weights. -/
theorem singlePenalty_limit (D : SteeringData n N) (e : Fin N → Signal d)
    (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e) {σ : ℝ} (hσ : 1 / 2 < σ)
    (m z : Fin N → ℝ) (r : ℝ) (i : Fin N) (hw : 0 < activationWeight D i) (hm : 0 < m i) :
    Tendsto (fun t => singlePenalty D e σ m z r t i / (t * rareMassScale σ t)) cheapLimit
      (𝓝 (penaltyLimit σ (activationWeight D i) (offerWeight D i) (m i) (z i))) := by
  let : cheapLimit.IsCountablyGenerated := by unfold cheapLimit; infer_instance
  have hβ := hw.trans_le (activationWeight_le_offerWeight D i)
  have h := normalizedOverlapPenalty_tendsto_of_scale hσ hβ hw hm
    observationScale_tendsto (assignedMass_limit e hσ m he hinj i hm)
    (extraVariance_vanishes σ) (z i)
  have h1 := (offeredWidth_ratio hσ (z i) r).mul h
  have hlim : 1 * (crossoverConstant σ * offerWeight D i ^ (1 - crossoverPower σ) *
      (activationWeight D i * m i) ^ crossoverPower σ * Real.exp (-crossoverPower σ * z i)) =
      penaltyLimit σ (activationWeight D i) (offerWeight D i) (m i) (z i) := by
    rw [penaltyLimit, one_mul, Real.rpow_def_of_pos hβ, Real.rpow_def_of_pos (mul_pos hw hm),
      mul_assoc (crossoverConstant σ), mul_assoc (crossoverConstant σ), ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [hlim] at h1
  apply h1.congr'
  have hsmall : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht1 => ⟨ht, ht1⟩⟩
  have ha : 0 < signalRadius σ := lt_trans (by norm_num) (signalRadius_gt_two hσ)
  have hh := (plateau_height_limit σ (z i)).comp observationScale_tendsto
  filter_upwards [hsmall, observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
    hh.eventually (Ioi_mem_nhds ha)] with t ht hR hH
  have hheight : 0 < height σ (observationScale t) (z i) := (div_pos_iff_of_pos_right hR).mp hH
  have hP : 0 < rareMassScale σ t := sourceMass_pos σ hR
  have hfun (v : ℝ) : overlapFactor (referenceLaw (offerWeight D i) (extraVariance σ t) v)
      (activeLaw σ (observationScale t) (activationWeight D i)
        (assignedMass e σ m t i / rareMassScale σ t) (z i) v) =
      scalarOverlap D e σ m z t i v := by
    unfold scalarOverlap activeLaw referenceLaw scalarDensity outputScale
    rw [sourceMass_eq, mul_assoc (activationWeight D i) _ (rareMassScale σ t),
      div_mul_cancel₀ _ hP.ne', mul_assoc (offerWeight D i)]
  simp only [normalizedOverlapPenalty, hfun, tariff_observationScale ht.1 ht.2.le,
    sourceMass_eq, singlePenalty]
  have htpos := ht.1
  field_simp

#print axioms offeredOverlap_le
#print axioms singlePenalty_limit

end
end Journal.SteeringGain
