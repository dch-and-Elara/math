import NSGain.Effort
import NSGain.Overlap
import ClassicalAchieve.Lower
import CapPacking.Packing
import Separation.FractionalRejection

namespace Journal.NSGain

open Gaussian Gaussian.Threshold Fractional Filter MeasureTheory Set
open ClassicalAchieve (affineEffort effortLimit penaltyLimit affineTrack affineTrack_finite real_affine_cost)
open scoped ENNReal Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

noncomputable section

variable {d n : ℕ}

def nonsignalingGain (d : ℕ) (σ : ℝ) : ℝ → ℝ :=
  normalizedGain (fun t => (affineValue d σ t).toReal)
    (fun t => (nonsignalingValue d σ t).toReal) (firstGainScale (gaussianScalarMaximum σ) σ)

def estimate (w : Weights n) (e : Fin n → Signal d) (σ m z r t : ℝ) : ℝ :=
  ((affineEffort d σ t - channelEffort σ (witness w e σ m z r t)) / rareMassScale σ t -
    ∑ i, (singlePenalty w e σ m z r t i / (t * rareMassScale σ t) +
      missPenalty w e σ m z r t i / (t * rareMassScale σ t))) / gaussianScalarMaximum σ

/-- Fixed finite packing: the exact gain estimate has a limit once the actual
missed-label penalty has been shown to vanish. -/
theorem estimate_limit (w : Weights n) (e : Fin n → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (hi : Function.Injective e) {σ m : ℝ} (hs : 1/2 < σ) (hm : 0 < m) (z r : ℝ)
    (hmiss : ∀ i, Tendsto (fun t => missPenalty w e σ m z r t i / (t * rareMassScale σ t))
      cheapLimit (𝓝 0)) :
    Tendsto (estimate w e σ m z r) cheapLimit
      (𝓝 ((∑ i, w.mass i) * gaussianScalarGain σ m z / gaussianScalarMaximum σ)) := by
  have heff := effort_gain_limit w e he hi hs hm z r
  have hp := tendsto_finsetSum Finset.univ (fun i _ =>
    (singlePenalty_limit w e he hi hs hm z r i).add (hmiss i))
  simp only [add_zero, ← Finset.sum_mul] at hp
  have h := (heff.sub hp).div_const (gaussianScalarMaximum σ)
  have hv : effortLimit σ m z - penaltyLimit σ m z = gaussianScalarGain σ m z := by
    unfold effortLimit penaltyLimit gaussianScalarGain scalarModeGain
    rw [Real.rpow_def_of_pos hm, mul_assoc (crossoverConstant σ), ← Real.exp_add]
    simp only [mul_comm (Real.log m) (crossoverPower σ), sub_eq_add_neg, neg_mul]
  rw [← mul_sub, hv] at h
  exact h

theorem real_tracking_bound (w : Weights n) (e : Fin n → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ m z r t : ℝ)
    (htrack : tracking σ (witness w e σ m z r t) ≤ affineTrack d σ t +
      ∑ i, (overlapLoss w e σ m z r t i + ENNReal.ofReal (missPenalty w e σ m z r t i))) :
    (tracking σ (witness w e σ m z r t)).toReal ≤ (affineTrack d σ t).toReal +
      ∑ i, (singlePenalty w e σ m z r t i + missPenalty w e σ m z r t i) := by
  let v := fun i => singlePenalty w e σ m z r t i + missPenalty w e σ m z r t i
  have hv (i : Fin n) : 0 ≤ v i := add_nonneg (singlePenalty_nonneg w e σ m z r t i)
    (missPenalty_nonneg w e σ m z r t i)
  have hsum : (∑ i, (overlapLoss w e σ m z r t i + ENNReal.ofReal (missPenalty w e σ m z r t i))) ≤
      ∑ i, ENNReal.ofReal (v i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    change _ ≤ ENNReal.ofReal (singlePenalty w e σ m z r t i + missPenalty w e σ m z r t i)
    rw [ENNReal.ofReal_add (singlePenalty_nonneg w e σ m z r t i) (missPenalty_nonneg w e σ m z r t i)]
    exact add_le_add_left (overlapLoss_le w e he σ m z r t i) _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hv i)] at hsum
  have h := htrack.trans (add_le_add_right hsum (affineTrack d σ t))
  have hf : affineTrack d σ t + ENNReal.ofReal (∑ i, v i) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨affineTrack_finite d σ t, ENNReal.ofReal_ne_top⟩
  have h' := ENNReal.toReal_mono hf h
  rw [ENNReal.toReal_add (affineTrack_finite d σ t) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hv i)] at h'
  exact h'

theorem estimate_le_nonsignalingGain (w : Weights n) (e : Fin n → Signal d) (he : ∀ i, ‖e i‖ = 1)
    {σ t : ℝ} (hs : 1/2 < σ) (ht : 0 < t) (ht1 : t < 1) (m z r : ℝ)
    (htrack : tracking σ (witness w e σ m z r t) ≤ affineTrack d σ t +
      ∑ i, (overlapLoss w e σ m z r t i + ENNReal.ofReal (missPenalty w e σ m z r t i))) :
    estimate w e σ m z r t ≤ nonsignalingGain d σ t := by
  let p := witness w e σ m z r t
  have hm := witness_finiteMoments w e σ m z r t
  have hval := value_le_witness_cost w e σ m z r t
  have hreal := ENNReal.toReal_mono (policyCost_finite_of_moments (t := t) hm).ne hval
  have h := real_tracking_bound w e he σ m z r t htrack
  have hv := (gaussianScalarMaximum_spec hs).1
  have hscale := firstGainScale_pos (σ := σ) hv ht ht1
  have hmass : 0 < rareMassScale σ t := pos_of_mul_pos_right hscale (mul_pos hv ht).le
  have hw : (nonsignalingValue d σ t).toReal ≤ t * channelEffort σ p + (affineTrack d σ t).toReal +
      ∑ i, (singlePenalty w e σ m z r t i + missPenalty w e σ m z r t i) := by
    rw [real_cost_components σ t ht.le p hm] at hreal
    linarith only [hreal, h]
  change estimate w e σ m z r t ≤
    ((affineValue d σ t).toReal - (nonsignalingValue d σ t).toReal) / _
  rw [real_affine_cost d σ t ht.le]
  apply (le_div_iff₀ hscale).mpr
  have hsum : (∑ i, (singlePenalty w e σ m z r t i / (t * rareMassScale σ t) +
      missPenalty w e σ m z r t i / (t * rareMassScale σ t))) =
      (∑ i, (singlePenalty w e σ m z r t i + missPenalty w e σ m z r t i)) /
        (t * rareMassScale σ t) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _ => (add_div ..).symm)
  unfold estimate
  rw [hsum]
  have hnorm :
      ((affineEffort d σ t - channelEffort σ p) / rareMassScale σ t -
        (∑ i, (singlePenalty w e σ m z r t i + missPenalty w e σ m z r t i)) /
          (t * rareMassScale σ t)) / gaussianScalarMaximum σ *
        firstGainScale (gaussianScalarMaximum σ) σ t =
      t * (affineEffort d σ t - channelEffort σ p) -
        ∑ i, (singlePenalty w e σ m z r t i + missPenalty w e σ m z r t i) := by
    unfold firstGainScale
    field_simp
  change _ * firstGainScale _ _ _ ≤ _
  rw [hnorm]
  linarith only [hw]

theorem fixed_packing_gain_lower (w : Weights n) (e : Fin n → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (hi : Function.Injective e) {σ m : ℝ} (hs : 1/2 < σ) (hm : 0 < m) (z r : ℝ)
    (hopt : gaussianScalarGain σ m z = gaussianScalarMaximum σ)
    (htrack : ∀ t, tracking σ (witness w e σ m z r t) ≤ affineTrack d σ t +
      ∑ i, (overlapLoss w e σ m z r t i + ENNReal.ofReal (missPenalty w e σ m z r t i)))
    (hmiss : ∀ i, Tendsto (fun t => missPenalty w e σ m z r t i / (t * rareMassScale σ t))
      cheapLimit (𝓝 0)) :
    GainLower cheapLimit (nonsignalingGain d σ) (∑ i, w.mass i) := by
  have H := estimate_limit w e he hi hs hm z r hmiss
  rw [hopt, mul_div_cancel_right₀ _ (gaussianScalarMaximum_spec hs).1.ne'] at H
  intro k hk
  have hsmall : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ ht ht1 => ⟨ht,ht1⟩⟩
  filter_upwards [hsmall, (tendsto_order.mp H).1 k hk] with t ht h
  exact h.trans_le (estimate_le_nonsignalingGain w e he hs ht.1 ht.2 m z r (htrack t))

/-- Finite weighted codes of the source paper give rates approaching the reciprocal cap fraction. -/
theorem exists_fractional_weights (d : ℕ) (hd : 2 ≤ d) {σ ε : ℝ}
    (hs : 1/2 < σ) (hε : 0 < ε) :
    ∃ (n : ℕ) (e : Fin n → Signal d) (w : Weights n),
      Function.Injective e ∧ (∀ i, ‖e i‖ = 1) ∧ (∀ i, 0 < w.mass i) ∧
      Separation.ballWeightBound e w.mass (signalRadius σ) ∧
      1 / CapPacking.f_d d hd (signalRadius σ) - ε ≤ ∑ i, w.mass i := by
  classical
  obtain ⟨n, e, w, hi, he, hw, hb, htot⟩ :=
    CapPacking.exists_finite_cap_packing d hd (signalRadius_gt_two hs) hε
  have hle (i : Fin n) : w i ≤ 1 := by
    let y := signalRadius σ • e i
    have hm : i ∈ Finset.univ.filter (fun j => dist (signalRadius σ • e j) y < 1) := by
      simp [y]
    exact (Finset.single_le_sum (f := w) (fun j _ => (hw j).le) hm).trans (hb y)
  refine ⟨n, e, ⟨w, fun i => (hw i).le, hle⟩, hi, he, hw, ?_, htot⟩
  apply Separation.ballWeightBound_of_openBalls (fun i => (hw i).le)
  intro y
  simpa only [dist_comm y] using hb y

end

end Journal.NSGain
