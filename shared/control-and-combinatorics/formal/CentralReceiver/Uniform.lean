import CentralReceiver.Finite
import Gaussian.NearGain

namespace Journal.CentralReceiver

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Comparison Journal.Coarse
  Journal.Posterior MeasureTheory Filter
open scoped Topology

private theorem posterior_gain_deviation (x : ℝ) : |1 - gain x| ≤ 1 := by
  have h₁ : gain x ≤ 1 := (div_le_iff₀ (variance_pos x)).2 (by unfold variance; linarith)
  have h₀ : 0 ≤ gain x := div_nonneg (sq_nonneg _) (variance_pos x).le
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith

set_option maxHeartbeats 750000 in
/-- At the near-gain scales the reference receiver-square integral on the
actual sender discarded event is bounded by its mass times `R²`. -/
theorem near_reference_receiverOffset_sq_discarded (d : ℕ) (σ γ : ℝ) (hγ : 0 < γ) :
    ∃ C > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      let a := affineSlope σ t
      let β := gain (a * σ)
      let h := observationScale t / 4
      (∫ s in discarded d a h, ‖receiverOffset β s‖ ^ 2 ∂law σ p (affineAction a)) ≤
        C * discardedProbability σ t p * observationScale t ^ 2 := by
  let u := (rareSlope σ) ^ 2 / 2 + 1
  have hu : (rareSlope σ) ^ 2 / 2 < u := by unfold u; linarith
  have hu₀ : 0 ≤ u := by unfold u; positivity
  obtain ⟨K,hK,hnear⟩ := near_bounds d σ γ hγ
  obtain ⟨S,hS,hsource⟩ := actual_source_square_event_log d σ
  let V := S * (u + K)
  let L := clipMultiple σ
  let M := noiseSquare d
  have hM : 0 ≤ M := noiseSquare_nonneg d
  have hV : 0 ≤ V := by unfold V; positivity
  refine ⟨1 + 2 * L ^ 2 + 4 * M + 16 * V, by positivity, ?_⟩
  have ht' : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ h₀ _ => h₀⟩
  filter_upwards [hnear, ht', observationScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ)),
    observationScale_tendsto.eventually (sourceMass_lower hu)] with t hnear ht hR htail
  intro p hp
  let a := affineSlope σ t
  let β := gain (a * σ)
  let R := observationScale t
  let h := R / 4
  let B := clipRadius σ t
  let q := discardedProbability σ t p
  have hq : 0 ≤ q := measureReal_nonneg
  have hh : 0 ≤ h := div_nonneg (zero_le_one.trans hR) (by norm_num)
  have ha₂ : a ^ 2 ≤ 4 := by
    obtain ⟨⟨h₀,h₂⟩,_⟩ := affineSlope_spec σ ht.le
    exact (pow_le_pow_left₀ (show 0 ≤ a from h₀) (show a ≤ 2 from h₂) 2).trans_eq (by norm_num)
  have htail' : Real.exp (-u * R ^ 2) ≤ K * q * R ^ 2 :=
    htail.trans (show rareMassScale σ t ≤ K * q * R ^ 2 from (hnear p hp).rare)
  have hsrc : discardedSourceSquare σ a h p ≤ V * q * R ^ 2 := by
    have hs := hsource p (discarded d a h)
    change discardedSourceSquare σ a h p ≤ S * (q * Real.log (Real.exp 1 / q)) at hs
    have hl := (log_budget hq (u * R ^ 2)).trans
      (add_le_add le_rfl (show Real.exp (-(u * R ^ 2)) ≤ K * q * R ^ 2 by simpa only [neg_mul] using htail'))
    have hV' := mul_le_mul_of_nonneg_left hl hS.le
    unfold V
    linarith only [hs, hV']
  have hcap : (2 * B ^ 2 + 4 * M) * q ≤ (2 * L ^ 2 + 4 * M) * q * R ^ 2 := by
    have hB : B ^ 2 = L ^ 2 * R ^ 2 := by unfold B L R clipRadius; rw [mul_pow]
    rw [hB]
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hR : 1 ≤ R ^ 2) (mul_nonneg hM hq)]
  have hx : 4 * a ^ 2 * discardedSourceSquare σ a h p ≤ 16 * (V * q * R ^ 2) := by
    have h₀ : 0 ≤ discardedSourceSquare σ a h p := integral_nonneg (fun _ => sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right (show 4 * a ^ 2 ≤ 16 by linarith) h₀).trans
      (mul_le_mul_of_nonneg_left hsrc (by norm_num))
  have he := affine_receiverOffset_sq_discarded_le σ a β h B p hh
    (posterior_gain_deviation (a * σ)) (hp.bounded.static σ)
  change (∫ s in discarded d a h, ‖receiverOffset β s‖ ^ 2 ∂law σ p (affineAction a)) ≤
    (2 * B ^ 2 + 4 * M) * q + 4 * a ^ 2 * discardedSourceSquare σ a h p at he
  change (∫ s in discarded d a h, ‖receiverOffset β s‖ ^ 2 ∂law σ p (affineAction a)) ≤
    (1 + 2 * L ^ 2 + 4 * M + 16 * V) * q * R ^ 2
  linarith only [he, hcap, hx, mul_nonneg hq (sq_nonneg R)]

theorem near_clipped_receiverOffset_sq_discarded (d : ℕ) (σ γ : ℝ) (hγ : 0 < γ) :
    ∃ C > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      let a := affineSlope σ t
      let β := gain (a * σ)
      let h := observationScale t / 4
      (∫ s in discarded d a h, ‖receiverOffset β s‖ ^ 2 ∂clippedLaw σ a h p) ≤
        C * discardedProbability σ t p * observationScale t ^ 2 := by
  obtain ⟨C,hC,he⟩ := near_reference_receiverOffset_sq_discarded d σ γ hγ
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with t ht
  intro p hp
  dsimp only
  rw [clippedLaw_restrict_eq_affine_discarded σ (affineSlope σ t) (observationScale t / 4) p]
  exact ht p hp

#print axioms near_reference_receiverOffset_sq_discarded
#print axioms near_clipped_receiverOffset_sq_discarded

end Journal.CentralReceiver
