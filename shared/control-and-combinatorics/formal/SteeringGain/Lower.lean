import SteeringGain.Penalty
import SteeringGain.Effort
import Gaussian.CodeGain

namespace Journal.SteeringGain

open Journal.Gaussian Journal.GeneralSteering Journal.GeneralRate
open Filter MeasureTheory
open ClassicalAchieve (affineTrack affineEffort effortLimit)
open NSGain (tracking channelEffort)
open scoped ENNReal Topology BigOperators

noncomputable section
variable {d n N : ℕ}

def missDelta (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) : ℝ :=
  (tracking σ (witness D e σ m z r t).toNonSignaling).toReal -
    (retainedTracking D e σ m z r t).toReal

theorem real_retained_bound (D : SteeringData n N) (e : Fin N → Signal d)
    (he : ∀ i, ‖e i‖ = 1) (σ : ℝ) (m z : Fin N → ℝ) (r t : ℝ)
    (hw : ∀ i, 0 < activationWeight D i) :
    (retainedTracking D e σ m z r t).toReal ≤ (affineTrack d σ t).toReal +
      ∑ i, singlePenalty D e σ m z r t i := by
  have hsum : (∑ i, offeredOverlap D e σ m z r t i) ≤
      ENNReal.ofReal (∑ i, singlePenalty D e σ m z r t i) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => singlePenalty_nonneg D e σ m z r t i)]
    exact Finset.sum_le_sum fun i _ =>
      offeredOverlap_le D e he σ m z r t i ((hw i).trans_le (activationWeight_le_offerWeight D i))
  have hle := (retainedTracking_le D e σ m z r t).trans (add_le_add_right hsum _)
  have hf := ClassicalAchieve.affineTrack_finite d σ t
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf, ENNReal.ofReal_ne_top⟩) hle
  rw [ENNReal.toReal_add hf ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => singlePenalty_nonneg D e σ m z r t i))] at h
  exact h

def estimate (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) : ℝ :=
  ((affineEffort d σ t - channelEffort σ (witness D e σ m z r t).toNonSignaling) /
    rareMassScale σ t - (∑ i, singlePenalty D e σ m z r t i) / (t * rareMassScale σ t) -
    missDelta D e σ m z r t / (t * rareMassScale σ t)) / gaussianScalarMaximum σ

def totalModeGain (D : SteeringData n N) (σ : ℝ) (m z : Fin N → ℝ) : ℝ :=
  ∑ i, steeringModeGain (signalRadius σ) (rareSlope σ) (effortCoefficient σ) (crossoverPower σ)
    (crossoverConstant σ) (activationWeight D i) (offerWeight D i) (m i) (z i)

theorem estimate_limit (D : SteeringData n N) (e : Fin N → Signal d) {σ r : ℝ}
    (hσ : 1 / 2 < σ) (hr : 1 < r) (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e)
    (hclose : CloseOrthogonal D e σ) (m z : Fin N → ℝ) (hw : ∀ i, 0 < activationWeight D i)
    (hm : ∀ i, 0 < m i) :
    Tendsto (estimate D e σ m z r) cheapLimit
      (𝓝 (totalModeGain D σ m z / gaussianScalarMaximum σ)) := by
  have heff := effort_gain_limit D e he hinj hσ m z hm r
  have hp := tendsto_finsetSum Finset.univ (fun i _ => singlePenalty_limit D e he hinj hσ m z r i (hw i) (hm i))
  have hp' : Tendsto (fun t => (∑ i, singlePenalty D e σ m z r t i) /
      (t * rareMassScale σ t)) cheapLimit
      (𝓝 (∑ i, penaltyLimit σ (activationWeight D i) (offerWeight D i) (m i) (z i))) := by
    apply hp.congr
    intro t
    rw [Finset.sum_div]
  have hmiss : Tendsto (fun t => missDelta D e σ m z r t / (t * rareMassScale σ t))
      cheapLimit (𝓝 0) := witness_tracking_minus_retained_limit D e hσ hr he hinj hclose m z hm
  have h := ((heff.sub hp').sub hmiss).div_const (gaussianScalarMaximum σ)
  rw [sub_zero, ← Finset.sum_sub_distrib] at h
  have hmode : (∑ i, (activationWeight D i * effortLimit σ (m i) (z i) -
      penaltyLimit σ (activationWeight D i) (offerWeight D i) (m i) (z i))) =
      totalModeGain D σ m z := by
    unfold totalModeGain
    apply Finset.sum_congr rfl
    intro i _
    unfold effortLimit penaltyLimit steeringModeGain
    ring
  rw [hmode] at h
  exact h

private theorem estimate_mul_scale (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) (ht : t ≠ 0) (hP : rareMassScale σ t ≠ 0)
    (hψ : gaussianScalarMaximum σ ≠ 0) :
    estimate D e σ m z r t * firstGainScale (gaussianScalarMaximum σ) σ t =
      t * (affineEffort d σ t - channelEffort σ (witness D e σ m z r t).toNonSignaling) -
      (∑ i, singlePenalty D e σ m z r t i) - missDelta D e σ m z r t := by
  unfold estimate firstGainScale
  field_simp

/-- The normalized lower estimate is achieved by the specified physical witness,
before taking the infimum over finite-dimensional quantum policies. -/
theorem estimate_le_witnessGain (D : SteeringData n N) (e : Fin N → Signal d)
    (he : ∀ i, ‖e i‖ = 1) {σ t : ℝ} (hσ : 1 / 2 < σ) (ht : 0 < t) (ht1 : t < 1)
    (m z : Fin N → ℝ) (r : ℝ) (hw : ∀ i, 0 < activationWeight D i) :
    estimate D e σ m z r t ≤ relativeGain d σ
      (fun s => policyCost σ s (witness D e σ m z r s).toNonSignaling) t := by
  have hψ := (gaussianScalarMaximum_spec hσ).1
  have hscale := firstGainScale_pos (σ := σ) hψ ht ht1
  have hP : 0 < rareMassScale σ t := pos_of_mul_pos_right hscale (mul_pos hψ ht).le
  have htrack := real_retained_bound D e he σ m z r t hw
  change estimate D e σ m z r t ≤
    ((affineValue d σ t).toReal - (policyCost σ t (witness D e σ m z r t).toNonSignaling).toReal) /
      firstGainScale (gaussianScalarMaximum σ) σ t
  apply (le_div_iff₀ hscale).mpr
  rw [estimate_mul_scale D e σ m z r t ht.ne' hP.ne' hψ.ne',
    ClassicalAchieve.real_affine_cost d σ t ht.le,
    NSGain.real_cost_components σ t ht.le _ (witness_finiteMoments D e σ m z r t), missDelta]
  linarith only [htrack]

theorem estimate_le_quantumGain (D : SteeringData n N) (e : Fin N → Signal d)
    (he : ∀ i, ‖e i‖ = 1) {σ t : ℝ} (hσ : 1 / 2 < σ) (ht : 0 < t) (ht1 : t < 1)
    (m z : Fin N → ℝ) (r : ℝ) (hw : ∀ i, 0 < activationWeight D i) :
    estimate D e σ m z r t ≤ relativeGain d σ (quantumValue d σ) t := by
  have hreal := ENNReal.toReal_mono
    (policyCost_finite_of_moments (t := t) (witness_finiteMoments D e σ m z r t)).ne
    (quantumValue_le_witness_cost D e σ m z r t)
  refine (estimate_le_witnessGain D e he hσ ht ht1 m z r hw).trans ?_
  apply div_le_div_of_nonneg_right (sub_le_sub_left hreal _)
  exact (firstGainScale_pos (σ := σ) (gaussianScalarMaximum_spec hσ).1 ht ht1).le

/-- Every strict lower coefficient of the weight sum is eventually attained by
the actual finite-dimensional quantum value, using independent masses and heights. -/
theorem quantum_gain_lower (D : SteeringData n N) (e : Fin N → Signal d) {σ : ℝ}
    (hσ : 1 / 2 < σ) (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e)
    (hclose : CloseOrthogonal D e σ) (hw : ∀ i, 0 < activationWeight D i) :
    GainLower cheapLimit (relativeGain d σ (quantumValue d σ))
      (∑ i, gainWeight D (signalRadius σ) i) := by
  obtain ⟨hψ, m₀, hm₀, z₀, hopt⟩ := gaussianScalarMaximum_spec hσ
  let a := signalRadius σ
  let r := a / 2
  have hr : 1 < r := by dsimp [r, a]; linarith [signalRadius_gt_two hσ]
  let m (i : Fin N) := gainWeight D a i * m₀ / activationWeight D i
  let z (i : Fin N) := z₀ - effortCoefficient σ * Real.log (gainWeight D a i / activationWeight D i)
  have hm (i : Fin N) : 0 < m i :=
    div_pos (mul_pos (steeringWeight_pos _ _ _) hm₀) (hw i)
  have hlim := estimate_limit D e hσ hr he hinj hclose m z hw hm
  have hsum : totalModeGain D σ m z =
      (∑ i, gainWeight D a i) * gaussianScalarGain σ m₀ z₀ :=
    sum_rescaled_mode_gain D Finset.univ (K := crossoverConstant σ)
      (rareSlope_pos hσ) hm₀ (effort_radius_identity hσ) (crossover_power_identity hσ) (fun i _ => hw i)
  rw [hsum, hopt, mul_div_cancel_right₀ _ hψ.ne'] at hlim
  intro k hk
  have hsmall : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht1 => ⟨ht, ht1⟩⟩
  filter_upwards [hsmall, (tendsto_order.mp hlim).1 k hk] with t ht hk'
  exact hk'.trans_le (estimate_le_quantumGain D e he hσ ht.1 ht.2 m z r hw)

theorem gainWeight_eq_rpow (D : SteeringData n N) (a : ℝ) (i : Fin N)
    (hw : 0 < activationWeight D i) :
    gainWeight D a i = activationWeight D i ^ (a - 1) / offerWeight D i ^ (a - 2) := by
  have hβ := hw.trans_le (activationWeight_le_offerWeight D i)
  rw [gainWeight, steeringWeight, Real.rpow_def_of_pos hw, Real.rpow_def_of_pos hβ,
    Real.exp_sub, mul_comm (a - 1), mul_comm (a - 2)]

private theorem le_gain_liminf {g : ℝ → ℝ} {b : ℝ} (hg : GainLower cheapLimit g b) :
    (b : EReal) ≤ Filter.liminf (fun t => (g t : EReal)) cheapLimit := by
  by_contra! h
  obtain ⟨k, hkl, hk⟩ := EReal.exists_between_coe_real h
  have hev : ∀ᶠ t in cheapLimit, (k : EReal) ≤ (g t : EReal) :=
    (hg k (EReal.coe_lt_coe_iff.mp hk)).mono fun _ ht => (EReal.coe_lt_coe ht).le
  exact hkl.not_ge (Filter.le_liminf_of_le (h := hev))

/-- The finite-steering lower bound for the matrix quantum value. -/
theorem quantum_gain_liminf (D : SteeringData n N) (e : Fin N → Signal d) {σ : ℝ}
    (hσ : 1 / 2 < σ) (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e)
    (hclose : CloseOrthogonal D e σ) (hw : ∀ i, 0 < activationWeight D i) :
    ((∑ i, activationWeight D i ^ (signalRadius σ - 1) /
        offerWeight D i ^ (signalRadius σ - 2) : ℝ) : EReal) ≤
      Filter.liminf (fun t => (relativeGain d σ (quantumValue d σ) t : EReal)) cheapLimit := by
  simp_rw [← gainWeight_eq_rpow D (signalRadius σ) _ (hw _)]
  exact le_gain_liminf (quantum_gain_lower D e hσ he hinj hclose hw)

/-- The paper's finite-steering lower bound for the unrestricted normal
tensor-product quantum value, with the original real-power coefficient. -/
theorem normal_quantum_gain_liminf (D : SteeringData n N) (e : Fin N → Signal d) {σ : ℝ}
    (hσ : 1 / 2 < σ) (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e)
    (hclose : CloseOrthogonal D e σ) (hw : ∀ i, 0 < activationWeight D i) :
    ((∑ i, activationWeight D i ^ (signalRadius σ - 1) /
        offerWeight D i ^ (signalRadius σ - 2) : ℝ) : EReal) ≤
      Filter.liminf (fun t => (relativeGain d σ (normalDensityValue d σ) t : EReal)) cheapLimit := by
  simp_rw [← gainWeight_eq_rpow D (signalRadius σ) _ (hw _)]
  apply le_gain_liminf
  intro k hk
  have hpos : ∀ᶠ t in cheapLimit, 0 ≤ t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht.le⟩
  filter_upwards [hpos, quantum_gain_lower D e hσ he hinj hclose hw k hk] with t ht h
  simpa only [relativeGain, normalizedGain, unrestrictedQuantumValue_eq d σ t ht] using h

#print axioms real_retained_bound
#print axioms estimate_limit
#print axioms estimate_le_witnessGain
#print axioms estimate_le_quantumGain
#print axioms quantum_gain_lower
#print axioms quantum_gain_liminf
#print axioms normal_quantum_gain_liminf

end
end Journal.SteeringGain
