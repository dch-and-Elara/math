import Gaussian.FixedFiveGain
import Gaussian.Randomization
import Ensembles.NormalDensityBridge

namespace Journal.Gaussian
open Filter
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open scoped ComplexOrder ENNReal Topology

/-- The normal trace-one tensor model and the matrix model have the same
infimum for every nonnegative tariff. -/
theorem unrestrictedQuantumValue_eq (d : ℕ) (σ t : ℝ) (ht : 0 ≤ t) :
    normalDensityValue d σ t = quantumValue d σ t :=
  normalDensityValue_eq_quantumValue d σ t ht

theorem physical_quantumGain_lower :
    ∃ s > (1 : ℝ) / 2, ∀ σ > s,
      GainLower cheapLimit (actualGain σ (normalDensityValue 4 σ))
        (Cell.totalSteering (signalRadius σ)) ∧ 24 < Cell.totalSteering (signalRadius σ) := by
  obtain ⟨s, hs, h⟩ := quantumGain_gt_twentyFour
  refine ⟨s, hs, fun σ hσ => ⟨?_, (h σ hσ).2.1⟩⟩
  intro k hk
  have hn : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ hp _ => hp⟩
  filter_upwards [hn,(h σ hσ).1 k hk] with t ht hg
  simpa only [actualGain,normalizedGain,unrestrictedQuantumValue_eq _ _ _ ht.le] using hg

/-- Two remaining comparisons suffice. The constructed state, the Gaussian
cost of its policy, and the asymptotic lower gain are all discharged here. -/
theorem fixedFive_of_converses {s : ℝ}
    (hclass : ∀ σ > s, GainUpper cheapLimit (actualGain σ (deterministicValue 4 σ)) 24)
    (hgap : ∀ σ > s, ∃ u v, GainUpper cheapLimit (actualGain σ (quantumValue 4 σ)) u ∧
      GainLower cheapLimit (actualGain σ (nonsignalingValue 4 σ)) v ∧ u < v) :
    GaussianTrichotomyFixedFiveTarget := by
  obtain ⟨ρ, hρ, b, hb, hw⟩ := fixedFive_realised_gain
  refine ⟨ρ, hρ, max b s, hb.trans_le (le_max_left _ _), fun σ hσ => ?_⟩
  obtain ⟨hbσ, hsσ⟩ := max_lt_iff.mp hσ
  obtain ⟨p, hp, hl, h24⟩ := hw σ hbσ
  obtain ⟨u, v, hu, hv, huv⟩ := hgap σ hsσ
  have ht := firstGainScale_eventually_pos (σ := σ) (gaussianScalarMaximum_spec (hb.trans hbσ)).1
  have hdet := hclass σ hsσ
  unfold actualGain at hl hu hv hdet
  have hqc := eventually_cost_lt_of_gain_gap ht hl hdet h24
  have hnq := eventually_cost_lt_of_gain_gap ht hv hu huv
  have lift {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hlt : a.toReal < b.toReal) : a < b := by
    by_contra! h
    exact (not_le_of_gt hlt) (ENNReal.toReal_mono ha h)
  apply eventually_cheapLimit_iff.mp
  filter_upwards [hqc,hnq] with t hc hn
  exact ⟨lift (nonsignalingValue_lt_top 4 σ t).ne hn, p t, (hp t).1, (hp t).2,
    lift (policyCost_finite_of_moments (hp t).2).ne hc⟩

theorem physical_values_of_fixedFive (h : GaussianTrichotomyFixedFiveTarget) :
    ∃ s > (1 : ℝ) / 2, ∀ σ > s, ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
      nonsignalingValue 4 σ t < normalDensityValue 4 σ t ∧
      normalDensityValue 4 σ t < randomizedValue 4 σ t := by
  obtain ⟨s,hs,hg⟩ := fixedFive_implies_strict h
  refine ⟨s,hs,fun σ hσ => ?_⟩
  obtain ⟨ε,hε,he⟩ := hg σ hσ
  refine ⟨ε,hε,fun t ht hlt => ?_⟩
  rw [unrestrictedQuantumValue_eq _ _ _ ht.le,randomizedValue_eq]
  exact he t ht hlt

#print axioms physical_quantumGain_lower
#print axioms fixedFive_of_converses
#print axioms physical_values_of_fixedFive
end Journal.Gaussian
