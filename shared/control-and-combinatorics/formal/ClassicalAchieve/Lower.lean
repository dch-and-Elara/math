import ClassicalAchieve.Effort
import ClassicalAchieve.Tracking
import Gaussian.ClassicalTarget
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.EReal.Basic

namespace Journal.ClassicalAchieve

open Gaussian Gaussian.Threshold Journal.LinearControl Filter MeasureTheory Set
open scoped ENNReal Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

noncomputable section

variable {d : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]

theorem cost_components (σ t : ℝ) (p : DeterministicPolicy d)
    (he : Integrable (fun x => ‖p.sender x - x‖ ^ 2) (sourceLaw d σ)) :
    policyCost σ t p.toNonSignaling =
      ENNReal.ofReal t * ENNReal.ofReal (effort σ p) + tracking σ p := by
  unfold policyCost tracking
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 2
  rw [p.actualLaw_lintegral σ (by fun_prop)]
  have h (x : Signal d) :
      (∫⁻ y, noiseLikelihood (y - p.sender x) * ENNReal.ofReal (‖p.sender x - x‖^2)) =
        ENNReal.ofReal (‖p.sender x - x‖^2) := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self,
      noiseLikelihood_integrates_to_one, one_mul]
  simp_rw [h]
  exact (ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ fun _ => sq_nonneg _)).symm

theorem real_cost_components (σ t : ℝ) (ht : 0 ≤ t) (p : DeterministicPolicy d)
    (he : Integrable (fun x => ‖p.sender x - x‖ ^ 2) (sourceLaw d σ))
    (hm : FiniteActionMoments σ p.toNonSignaling) :
    (policyCost σ t p.toNonSignaling).toReal = t * effort σ p + (tracking σ p).toReal := by
  have h := policyCost_finite_of_moments (t := t) hm
  rw [cost_components σ t p he, ENNReal.add_lt_top] at h
  have he0 : 0 ≤ effort σ p := integral_nonneg fun _ => sq_nonneg _
  rw [cost_components σ t p he, ENNReal.toReal_add h.1.ne h.2.ne, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal he0]

private theorem affine_sender (σ t : ℝ) (x : Signal d) :
    (slopeAffinePolicy d σ (affineSlope σ t)).toDeterministic.sender x = affineSlope σ t • x := by
  simp [slopeAffinePolicy, AffinePolicy.toDeterministic]

private theorem affine_receiver (σ t : ℝ) (y : Signal d) :
    (slopeAffinePolicy d σ (affineSlope σ t)).toDeterministic.receiver y = baseAction σ t y := by
  simp [slopeAffinePolicy, AffinePolicy.toDeterministic, baseAction, decoderSlope,
    Journal.Receiver.betaSlope, mul_comm (σ ^ 2)]

private theorem affineEffort_integrable (σ t : ℝ) :
    Integrable (fun x : Signal d => ‖affineSlope σ t • x - x‖ ^ 2) (sourceLaw d σ) := by
  have h (x : Signal d) : affineSlope σ t • x - x = (affineSlope σ t - 1) • x := by simp [sub_smul]
  simp_rw [h, norm_smul, mul_pow]
  exact (source_square_integrable d σ).const_mul _

theorem affineTrack_eq (d : ℕ) (σ t : ℝ) :
    tracking σ (slopeAffinePolicy d σ (affineSlope σ t)).toDeterministic = affineTrack d σ t := by
  rw [tracking_observation, affineTrack]
  simp_rw [affine_sender, affine_receiver, affineTrackAt]

theorem affineTrack_finite (d : ℕ) (σ t : ℝ) : affineTrack d σ t ≠ ⊤ := by
  let a := slopeAffinePolicy d σ (affineSlope σ t)
  have he : Integrable (fun x => ‖a.toDeterministic.sender x - x‖^2) (sourceLaw d σ) := by
    simpa only [a, affine_sender] using affineEffort_integrable (d := d) σ t
  have h := policyCost_finite_of_moments (t := t) (affinePolicy_finiteActionMoments σ a)
  rw [cost_components σ t _ he, ENNReal.add_lt_top] at h
  exact (affineTrack_eq d σ t) ▸ h.2.ne

theorem real_affine_cost (d : ℕ) (σ t : ℝ) (ht : 0 ≤ t) :
    (affineValue d σ t).toReal = t * affineEffort d σ t + (affineTrack d σ t).toReal := by
  let a := slopeAffinePolicy d σ (affineSlope σ t)
  have he : Integrable (fun x => ‖a.toDeterministic.sender x - x‖^2) (sourceLaw d σ) := by
    simpa only [a, affine_sender] using affineEffort_integrable (d := d) σ t
  rw [← affineSlope_policy_attains d σ t ht,
    real_cost_components σ t ht _ he (affinePolicy_finiteActionMoments σ a),
    affineTrack_eq, effort, affineEffort]
  simp only [a, affine_sender]

/-- Bound on the real tracking increment of the actual measurable witness. -/
theorem real_tracking_bound (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1) (σ m z r t : ℝ) :
    (tracking σ (witness e σ m z r t)).toReal ≤ (affineTrack d σ t).toReal +
      ∑ i, (singlePenalty e σ m z r t i + missPenalty e σ m z r t i) := by
  let v := fun i => singlePenalty e σ m z r t i + missPenalty e σ m z r t i
  have hv (i : ι) : 0 ≤ v i := add_nonneg (singlePenalty_nonneg e σ m z r t i)
    (missPenalty_nonneg e σ m z r t i)
  have h := witness_tracking_le e he σ m z r t
  have hvsum : (∑ i, (ENNReal.ofReal (singlePenalty e σ m z r t i) +
      ENNReal.ofReal (missPenalty e σ m z r t i))) = ∑ i, ENNReal.ofReal (v i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (ENNReal.ofReal_add (singlePenalty_nonneg e σ m z r t i)
      (missPenalty_nonneg e σ m z r t i)).symm
  rw [hvsum] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hv i)] at h
  have hf : affineTrack d σ t + ENNReal.ofReal (∑ i, v i) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨affineTrack_finite d σ t, ENNReal.ofReal_ne_top⟩
  have h' := ENNReal.toReal_mono hf h
  rw [ENNReal.toReal_add (affineTrack_finite d σ t) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hv i)] at h'
  exact h'

def deterministicGain (d : ℕ) (σ : ℝ) : ℝ → ℝ :=
  normalizedGain (fun t => (affineValue d σ t).toReal)
    (fun t => (deterministicValue d σ t).toReal) (firstGainScale (gaussianScalarMaximum σ) σ)

def estimate (e : ι → Signal d) (σ m z r t : ℝ) : ℝ :=
  ((affineEffort d σ t - effort σ (witness e σ m z r t)) / rareMassScale σ t -
    ∑ i, (singlePenalty e σ m z r t i / (t * rareMassScale σ t) +
        missPenalty e σ m z r t i / (t * rareMassScale σ t))) / gaussianScalarMaximum σ

theorem estimate_limit (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1) (hi : Function.Injective e)
    {σ m r : ℝ} (hs : 1/2 < σ) (hm : 0 < m) (hr : 1 < r)
    (hd : Pairwise fun i j => 2 ≤ dist (signalRadius σ • e i) (signalRadius σ • e j)) (z : ℝ) :
    Tendsto (estimate e σ m z r) cheapLimit
      (𝓝 ((Fintype.card ι : ℝ) * gaussianScalarGain σ m z / gaussianScalarMaximum σ)) := by
  have heff := effort_gain_limit e he hi hs hm z r
  have hp := tendsto_finsetSum Finset.univ (fun i _ =>
    (singlePenalty_limit e he hi hs hm z r i).add (missPenalty_limit e he hi hs hm hr hd z i))
  simp only [add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  have h := (heff.sub hp).div_const (gaussianScalarMaximum σ)
  have hv : effortLimit σ m z - penaltyLimit σ m z = gaussianScalarGain σ m z := by
    unfold effortLimit penaltyLimit gaussianScalarGain scalarModeGain
    rw [Real.rpow_def_of_pos hm, mul_assoc (crossoverConstant σ), ← Real.exp_add]
    simp only [mul_comm (Real.log m) (crossoverPower σ), sub_eq_add_neg, neg_mul]
  rw [← mul_sub, hv] at h
  exact h

set_option maxHeartbeats 1800000 in
theorem estimate_le_deterministicGain (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1)
    {σ t : ℝ} (hs : 1/2 < σ) (ht : 0 < t) (ht1 : t < 1) (m z r : ℝ) :
    estimate e σ m z r t ≤ deterministicGain d σ t := by
  let p := witness e σ m z r t
  have hm := witness_finiteMoments e he σ m z r t
  have heff := witness_effort_integrable e he σ m z r t
  have hp : deterministicValue d σ t ≤ policyCost σ t p.toNonSignaling :=
    iInf_le (fun q : {q : DeterministicPolicy d //
      FiniteActionMoments σ q.toNonSignaling} => policyCost σ t q.1.toNonSignaling) ⟨p, hm⟩
  have hreal := ENNReal.toReal_mono (policyCost_finite_of_moments (t := t) hm).ne hp
  have h := (real_tracking_bound e he σ m z r t)
  have hscale := firstGainScale_pos (σ := σ) (gaussianScalarMaximum_spec hs).1 ht ht1
  have hv := (gaussianScalarMaximum_spec hs).1
  have hmass : 0 < rareMassScale σ t := pos_of_mul_pos_right hscale (mul_pos hv ht).le
  have hw : (deterministicValue d σ t).toReal ≤ t * effort σ p + (affineTrack d σ t).toReal +
      ∑ i, (singlePenalty e σ m z r t i + missPenalty e σ m z r t i) := by
    rw [real_cost_components σ t ht.le p heff hm] at hreal
    linarith only [hreal, h]
  change estimate e σ m z r t ≤
    ((affineValue d σ t).toReal - (deterministicValue d σ t).toReal) / _
  rw [real_affine_cost d σ t ht.le]
  apply (le_div_iff₀ hscale).mpr
  have hsum : (∑ i, (singlePenalty e σ m z r t i / (t * rareMassScale σ t) +
      missPenalty e σ m z r t i / (t * rareMassScale σ t))) =
      (∑ i, (singlePenalty e σ m z r t i + missPenalty e σ m z r t i)) /
        (t * rareMassScale σ t) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _ => (add_div ..).symm)
  unfold estimate
  rw [hsum]
  have hnorm :
      ((affineEffort d σ t - effort σ p) / rareMassScale σ t -
        (∑ i, (singlePenalty e σ m z r t i + missPenalty e σ m z r t i)) /
          (t * rareMassScale σ t)) / gaussianScalarMaximum σ *
        firstGainScale (gaussianScalarMaximum σ) σ t =
      t * (affineEffort d σ t - effort σ p) -
        ∑ i, (singlePenalty e σ m z r t i + missPenalty e σ m z r t i) := by
    unfold firstGainScale
    field_simp
  change _ * firstGainScale _ _ _ ≤ _
  rw [hnorm]
  linarith only [hw]

/-- Section 3 of the Gaussian control paper: every strict coefficient below the
maximum spherical code size is eventually attained by deterministic control. -/
theorem deterministic_gain_lower (d : ℕ) {σ : ℝ} (hs : 1/2 < σ) :
    GainLower cheapLimit (deterministicGain d σ) (sphericalCodeNumber d (signalRadius σ) : ℝ) := by
  classical
  let a := signalRadius σ
  have ha : 0 < a := lt_trans (by norm_num) (signalRadius_gt_two hs)
  obtain ⟨code, hcode⟩ := (sphericalCodeNumber_spec d a).1
  let e := fun i => a⁻¹ • code i
  have hscale (i) : a • e i = code i := by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have he (i) : ‖e i‖ = 1 := by
    have h : ‖code i‖ = a := by simpa [Metric.mem_sphere, dist_zero_right] using hcode.1 i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), h, inv_mul_cancel₀ ha.ne']
  have hd : Pairwise fun i j => 2 ≤ dist (signalRadius σ • e i) (signalRadius σ • e j) := by
    intro i j hij
    change 2 ≤ dist (a • e i) (a • e j)
    rw [hscale, hscale]
    exact hcode.2 hij
  have hi : Function.Injective e := by
    intro i j hij
    by_contra hne
    have h : 2 ≤ dist (signalRadius σ • e i) (signalRadius σ • e j) := hd hne
    rw [hij, dist_self] at h
    norm_num at h
  obtain ⟨hmax, m, hm, z, hopt⟩ := gaussianScalarMaximum_spec hs
  let r := a / 2
  have hr : 1 < r := by dsimp [r, a]; linarith [signalRadius_gt_two hs]
  have hlim := estimate_limit e he hi hs hm hr hd z
  rw [hopt, mul_comm _ (gaussianScalarMaximum σ), mul_div_cancel_left₀ _ hmax.ne'] at hlim
  simp only [Fintype.card_fin] at hlim
  intro k hk
  have hsmall : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ hp hl => ⟨hp, hl⟩⟩
  filter_upwards [hsmall, (tendsto_order.mp hlim).1 k hk] with t ht h
  exact h.trans_le (estimate_le_deterministicGain e he hs ht.1 ht.2 m z r)

/-- The extended-real liminf formulation of the classical achievable bound. -/
theorem deterministic_gain_liminf (d : ℕ) {σ : ℝ} (hs : 1/2 < σ) :
    ((sphericalCodeNumber d (signalRadius σ) : ℝ) : EReal) ≤
      Filter.liminf (fun t => (deterministicGain d σ t : EReal)) cheapLimit := by
  by_contra! h
  obtain ⟨k, hkl, hk⟩ := EReal.exists_between_coe_real h
  have hev : ∀ᶠ t in cheapLimit, (k : EReal) ≤ (deterministicGain d σ t : EReal) :=
    (deterministic_gain_lower d hs k (EReal.coe_lt_coe_iff.mp hk)).mono
      fun _ ht => (EReal.coe_lt_coe ht).le
  exact hkl.not_ge (Filter.le_liminf_of_le (h := hev))

end

#print axioms deterministic_gain_lower
#print axioms deterministic_gain_liminf

end Journal.ClassicalAchieve
