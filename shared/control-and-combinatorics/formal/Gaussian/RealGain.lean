import Gaussian.RealBound
import Gaussian.CostBridge

namespace Journal.Receiver
open Journal.Gaussian Filter
open scoped ENNReal Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

noncomputable def gainEstimate (σ m z r t : ℝ) :=
  (((affineSenderEffort σ t - channelEffort σ (realised σ m z r t).toNonSignaling) /
    rareMassScale σ t - ∑ i : Label, singlePenalty σ m z r t i / (t * rareMassScale σ t)) -
    (missPenalty σ m z r t).toReal / (t * rareMassScale σ t)) / gaussianScalarMaximum σ

theorem gainEstimate_limit {σ m r : ℝ} (hs : 1 / 2 < σ)
    (hc : Cell.SteeringCertificate (signalRadius σ)) (hr : 1 < r) (hm : 0 < m) (z : ℝ) :
    Tendsto (gainEstimate σ m z r) cheapLimit
      (𝓝 (cellObjective σ m z / gaussianScalarMaximum σ)) := by
  have he := witness_effort_gain hs hm z (nearestRule σ z r)
  have hp := tendsto_finsetSum (Finset.univ : Finset Label)
    (fun i _ => singlePenalty_tendsto hs hm z r i)
  have h := ((he.sub hp).sub (missPenalty_limit hs hc hr hm z)).div_const (gaussianScalarMaximum σ)
  have hv : cellObjective σ m z = (120 * Cell.activationWeight * (signalRadius σ * m *
        (effortCoefficient σ * (1 - Real.log (rareSlope σ * m)) - z)) -
        (∑ _i : Label, unitPenalty σ m z)) - 0 := by
    simp only [cellObjective, Cell.substate_trace, Cell.receiver_projection_trace, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, steeringModeGain, unitPenalty]
    ring
  rw [hv]
  exact h

theorem realised_estimate {σ t : ℝ} (hs : 1/2 < σ) (ht : 0 < t) (ht1 : t < 1) (m z r : ℝ) :
    gainEstimate σ m z r t ≤ actualGain σ
      (fun s => policyCost σ s (realised σ m z r s).toNonSignaling) t := by
  have hpos := (gaussianScalarMaximum_spec hs).1
  have hscale := firstGainScale_pos (σ := σ) hpos ht ht1
  have hP : 0 < rareMassScale σ t := pos_of_mul_pos_right hscale (mul_pos hpos ht).le
  have hadm := (witness_admissible σ m z t (nearestRule σ z r t)).2.1
  have ha : FiniteActionMoments σ (realised σ m z r t).toNonSignaling := hadm
  have hb := realised_loss σ m z r t
  simp only [gainEstimate,actualGain,normalizedGain]
  rw [real_affineValue σ t ht.le,real_cost_components ht.le ha,← Finset.sum_div]
  apply (le_div_iff₀ hscale).2
  unfold firstGainScale
  field_simp
  linarith only [hb]

/-- Actual Gaussian-channel cost of a fixed-state, finite-moment strategy. -/
theorem realised_gain_lower {σ m r : ℝ} (hs : 1/2 < σ)
    (hc : Cell.SteeringCertificate (signalRadius σ)) (hr : 1 < r) (hm : 0 < m) (z : ℝ) :
    GainLower cheapLimit (actualGain σ
      (fun t => policyCost σ t (realised σ m z r t).toNonSignaling))
      (cellObjective σ m z / gaussianScalarMaximum σ) := by
  intro k hk
  have hn : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ hp hl => ⟨hp,hl⟩⟩
  filter_upwards [hn,(tendsto_order.mp (gainEstimate_limit hs hc hr hm z)).1 k hk] with t ht h
  exact h.trans_le (realised_estimate hs ht.1 ht.2 m z r)

#print axioms realised_gain_lower
end Journal.Receiver
