import Gaussian.IntegratedLoss
import Gaussian.CostDecomposition

namespace Journal.Gaussian
open Coarse Comparison SourceUpper Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d : ℕ}

/-- A single remaining analytic input, stated on actual policies. -/
def CorrectionSmall (d : ℕ) (σ γ : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d,
    NearGain σ γ t p → -(δ * t * discardedProbability σ t p * observationScale t ^ 2) ≤
      rareCorrection σ t p

private theorem subcritical_balance {c t q R L v B E F X ξ : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hq : 0 ≤ q) (hb : B ≤ q * t^v) (hv : (1+L^2)*t^v ≤ c/4)
    (he : q * (c*t*R^2) ≤ E + B * ((1+L^2)*t*R^2) + 2*t*X)
    (hf : -(c/4*t*q*R^2) ≤ F) (h : E + F ≤ 0) (hx : X ≤ t ^ ξ) :
    q * R ^ 2 ≤ (4/c) * t ^ ξ := by
  have hb' := mul_le_mul_of_nonneg_right hb (show 0 ≤ (1+L^2)*t*R^2 by positivity)
  have hv' := mul_le_mul_of_nonneg_right hv (show 0 ≤ q*t*R^2 by positivity)
  have hx' := mul_le_mul_of_nonneg_left hx ht.le
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [he,hf,h,hb',hv',hx']

/-- Any subcritical tail of exponent ξ controls the entire discarded mass.
Both ε and ξ are fixed before choosing the policy. -/
theorem near_exponent_bound {σ γ ε ξ : ℝ} (hs : 1/2 < σ) (hγ : 0 < γ)
    (he : 0 < ε) (hL : 1 ≤ signalRadius σ/2-ε)
    (hξ : 0 < ξ) (hξ' : ξ < (signalRadius σ/2-ε)^2 / σ^2) (hc : CorrectionSmall d σ γ) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      discardedProbability σ t p * observationScale t^2 ≤ (4/subcriticalGap σ ε)*t^ξ := by
  let L := signalRadius σ/2-ε
  let c := subcriticalGap σ ε
  have hcp : 0 < c := subcriticalGap_pos hs he
  have ht : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  obtain ⟨v,hv,hsub⟩ := subcritical_mass d hs hγ (by norm_num : (0 : ℝ) < 1/32) he
  have hv' := (ht.rpow_const (p := v) (Or.inr hv.le)).const_mul (1+L^2)
  rw [Real.zero_rpow hv.ne',mul_zero] at hv'
  have ha := (affineSlope_zero_limit σ).abs.mul_const L
  rw [abs_zero,zero_mul] at ha
  have ht' : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ hp _ => hp⟩
  have htail := eventually_actual_tail_subset_le d (show 0 < σ by linarith)
    (show 0 < L from zero_lt_one.trans_le hL) hξ hξ'
  filter_upwards [ht',Threshold.observationScale_tendsto.eventually (eventually_gt_atTop (0:ℝ)),
    (tendsto_order.mp ha).2 (1/8) (by norm_num),hsub,(tendsto_order.mp hv').2 (c/4) (by positivity),
    htail,near_effort_correction d σ γ hγ,hc (c/4) (by positivity)] with t ht hR ha hB hb hx hf hh
  intro p hp
  let D := Coarse.discarded d (affineSlope σ t) (observationScale t/4)
  have h := integrated_subcritical_loss hs he ht hR hL ha.le p hp.moments
  exact subcritical_balance hcp ht measureReal_nonneg (hB p hp) hb.le h (hh p hp)
    (hf p hp) (hx p (D ∩ transcriptTail d L t) Set.inter_subset_right).2

#print axioms near_exponent_bound
end Journal.Gaussian
