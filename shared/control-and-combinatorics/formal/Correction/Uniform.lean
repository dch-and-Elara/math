import Correction.Finite
import Correction.Source
import Gaussian.NearGain

namespace Journal.Correction

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Comparison Journal.ComparisonBound
  Journal.Coarse Journal.Posterior MeasureTheory Filter
open scoped Topology

private theorem gain_deviation_le_one (x : ℝ) : |1 - gain x| ≤ 1 := by
  have h₁ : gain x ≤ 1 := (div_le_iff₀ (variance_pos x)).2 (by unfold variance; linarith)
  have h₀ : 0 ≤ gain x := div_nonneg (sq_nonneg _) (variance_pos x).le
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith

set_option maxHeartbeats 1200000 in
/-- Global receiver-square estimate under the unclipped affine likelihood.
The sender and receiver marks are exactly those of the original policy. -/
theorem near_reference_receiverOffset_sq (d : ℕ) (σ γ : ℝ) (hγ : 0 < γ) :
    ∃ C > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      let a := affineSlope σ t
      let β := gain (a * σ)
      (∫ s, ‖receiverOffset β s‖ ^ 2 ∂law σ p (affineAction a)) ≤
        C * discardedProbability σ t p * observationScale t ^ 4 := by
  let D := (rareSlope σ) ^ 2 / 2 + 1
  have hD : (rareSlope σ) ^ 2 / 2 < D := by unfold D; linarith
  have hDp : 0 ≤ D := by unfold D; positivity
  obtain ⟨K,hK,hnear⟩ := near_bounds d σ γ hγ
  obtain ⟨A,hA,F,hF,hweight⟩ := sender_weighted_source_square d σ D hDp
  obtain ⟨S,hS,hsource⟩ := actual_source_square_event_log d σ
  let U := (A + F) * K
  let V := S * (D + K)
  let L := clipMultiple σ
  let M := noiseSquare d
  let W := fourthMoment d
  let P := 4 * K + 2 * L ^ 2 + 4 * M + 16 * V
  let Q := (L ^ 2 + 1) * K + 4 * U
  have hW : 0 ≤ W := integral_nonneg (fun _ => by positivity)
  have hM : 0 ≤ M := noiseSquare_nonneg d
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨1 + Real.exp 2 * P + 8 * W * Q, by positivity, ?_⟩
  have hcheap : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ h₀ h₁ => ⟨h₀,h₁⟩⟩
  filter_upwards [hnear, hcheap, observationScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ)),
    observationScale_tendsto.eventually (sourceMass_lower hD)] with t ht hc hR htail
  intro p hp
  let a := affineSlope σ t
  let β := gain (a * σ)
  let R := observationScale t
  let h := R / 4
  let B := clipRadius σ t
  let q := discardedProbability σ t p
  let δ := clippedShift (d := d) a h
  let r := receiverOffset (d := d) β
  let μ := clippedLaw σ a h p
  let μ₀ := law σ p (affineAction a)
  have hb : |1 - β| ≤ 1 := gain_deviation_le_one (a * σ)
  have hB := hp.bounded.static σ
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hh : 0 ≤ h := div_nonneg hR₀ (by norm_num)
  have hq : 0 ≤ q := measureReal_nonneg
  have hR₂ : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hR₄ : R ^ 2 ≤ R ^ 4 := by nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hR₂)]
  have ha₂ : a ^ 2 ≤ 4 := by
    obtain ⟨⟨ha,h₂⟩,_⟩ := affineSlope_spec σ hc.1.le
    exact (pow_le_pow_left₀ (show 0 ≤ a from ha) (show a ≤ 2 from h₂) 2).trans_eq (by norm_num)
  have htail' : Real.exp (-D * R ^ 2) ≤ K * q * R ^ 2 :=
    htail.trans (show rareMassScale σ t ≤ K * q * R ^ 2 from (ht p hp).rare)
  have hkeep : keptSenderSquare σ a h p ≤ K * q * R ^ 2 :=
    (le_add_of_nonneg_right (show 0 ≤ discardedSenderSquare σ a h p from integral_nonneg (fun _ => sq_nonneg _))).trans
      (ht p hp).sender
  have htrack : keptTrackingSquare σ a β h p ≤ K * q * R ^ 2 := by
    have hT := (le_add_of_nonneg_right
      (show 0 ≤ discardedTrackingSquare σ a h p from integral_nonneg (fun _ => sq_nonneg _))).trans
      (ht p hp).tracking
    calc
      _ ≤ K * q * t * R ^ 2 := hT
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hc.2.le) (sq_nonneg _)
  have hsrc : discardedSourceSquare σ a h p ≤ V * q * R ^ 2 := by
    have hs := hsource p (discarded d a h)
    change discardedSourceSquare σ a h p ≤ S * (q * Real.log (Real.exp 1 / q)) at hs
    have hl := (log_budget hq (D * R ^ 2)).trans
      (add_le_add le_rfl (show Real.exp (-(D * R ^ 2)) ≤ K * q * R ^ 2 by simpa only [neg_mul] using htail'))
    have hv := mul_le_mul_of_nonneg_left hl hS.le
    unfold V
    linarith only [hs,hv]
  have hwsrc : weightedSenderSquare σ a h p ≤ U * q * R ^ 4 := by
    have hω (m : SenderMark d) : ‖δ m‖ ^ 2 ≤ R ^ 2 := by
      have hl := clippedShift_norm_le a h hh m
      have hR' : h ≤ R := by unfold h; linarith
      exact pow_le_pow_left₀ (norm_nonneg _) (hl.trans hR') 2
    have hw := hweight p (fun m => ‖δ m‖ ^ 2) R (R ^ 2)
      (by unfold δ; fun_prop) (fun _ => sq_nonneg _) hω (sq_nonneg _)
    change weightedSenderSquare σ a h p ≤
      A * R ^ 2 * keptSenderSquare σ a h p + F * R ^ 2 * Real.exp (-D * R ^ 2) at hw
    have hp₁ := mul_le_mul_of_nonneg_left hkeep (show 0 ≤ A * R ^ 2 by positivity)
    have hp₂ := mul_le_mul_of_nonneg_left htail' (show 0 ≤ F * R ^ 2 by positivity)
    unfold U
    linarith only [hw, hp₁, hp₂]
  have hclip : (∫ s, ‖r s‖ ^ 2 ∂μ) ≤ P * q * R ^ 2 := by
    have hi := clipped_receiverOffset_sq_le σ a β h B p hh hb hB
    have hcap : (2 * B ^ 2 + 4 * M) * q ≤ (2 * L ^ 2 + 4 * M) * q * R ^ 2 := by
      have h₂ : B ^ 2 = L ^ 2 * R ^ 2 := by unfold B L R clipRadius; rw [mul_pow]
      rw [h₂]
      nlinarith only [mul_le_mul_of_nonneg_left hR₂ (mul_nonneg hM hq)]
    have hz : 4 * a ^ 2 * discardedSourceSquare σ a h p ≤ 16 * (V * q * R ^ 2) := by
      have h₀ : 0 ≤ discardedSourceSquare σ a h p := integral_nonneg (fun _ => sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right (show 4 * a ^ 2 ≤ 16 by linarith) h₀).trans
        (mul_le_mul_of_nonneg_left hsrc (by norm_num))
    change (∫ s, ‖r s‖ ^ 2 ∂μ) ≤ 2 * keptTrackingSquare σ a β h p + 2 * keptSenderSquare σ a h p +
      (2 * B ^ 2 + 4 * M) * q + 4 * a ^ 2 * discardedSourceSquare σ a h p at hi
    unfold P
    linarith only [hi, htrack, hkeep, hcap, hz]
  have herr : (B ^ 2 + 1) * keptSenderSquare σ a h p + a ^ 2 * weightedSenderSquare σ a h p ≤ Q * q * R ^ 4 := by
    have hcap : B ^ 2 + 1 ≤ (L ^ 2 + 1) * R ^ 2 := by
      have h₂ : B ^ 2 = L ^ 2 * R ^ 2 := by unfold B L R clipRadius; rw [mul_pow]
      rw [h₂]
      linarith only [hR₂]
    have h₁ : (B ^ 2 + 1) * keptSenderSquare σ a h p ≤ (L ^ 2 + 1) * R ^ 2 * (K * q * R ^ 2) := by
      exact mul_le_mul hcap hkeep (integral_nonneg (fun _ => sq_nonneg _)) (by positivity)
    have h₂ : a ^ 2 * weightedSenderSquare σ a h p ≤ 4 * (U * q * R ^ 4) :=
      mul_le_mul ha₂ hwsrc (integral_nonneg (fun _ => by positivity)) (by norm_num)
    unfold Q
    linarith only [h₁,h₂]
  have hi := reference_receiverOffset_sq_le_clipped σ a β h B p hh hb hB
  have h₁ := mul_le_mul_of_nonneg_left (hclip.trans
    (mul_le_mul_of_nonneg_left hR₄ (show 0 ≤ P * q by positivity))) (Real.exp_pos 2).le
  have h₂ := mul_le_mul_of_nonneg_left herr (show 0 ≤ 8 * W by positivity)
  change (∫ s, ‖r s‖ ^ 2 ∂μ₀) ≤ (1 + Real.exp 2 * P + 8 * W * Q) * q * R ^ 4
  change (∫ s, ‖r s‖ ^ 2 ∂μ₀) ≤ Real.exp 2 * (∫ s, ‖r s‖ ^ 2 ∂μ) +
    8 * W * ((B ^ 2 + 1) * keptSenderSquare σ a h p + a ^ 2 * weightedSenderSquare σ a h p) at hi
  linarith only [hi,h₁,h₂,mul_nonneg hq (by positivity : 0 ≤ R ^ 4)]

#print axioms near_reference_receiverOffset_sq

end Journal.Correction
