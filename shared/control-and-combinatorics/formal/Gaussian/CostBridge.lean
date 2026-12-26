import Gaussian.QuantumValueFinite
import Gaussian.CellObjective
import Gaussian.PhysicalCode

namespace Journal.Gaussian

set_option maxRecDepth 4096
open Filter
open scoped ENNReal Topology

theorem fixedFive_implies_strict (h : GaussianTrichotomyFixedFiveTarget) :
    GaussianTrichotomyTarget := by
  obtain ⟨_,_,s,hs,h⟩ := h
  refine ⟨s,hs,fun σ hσ => ?_⟩
  obtain ⟨ε,hε,h⟩ := h σ hσ
  refine ⟨ε,hε,fun t ht hεt => ?_⟩
  obtain ⟨hn,p,_,hp,hc⟩ := h t ht hεt
  let q : {p : FiniteQuantumPolicy 4 5 // FiniteActionMoments σ p.toNonSignaling} := ⟨p,hp⟩
  have hh : quantumValue 4 σ t ≤ policyCost σ t p.toNonSignaling :=
    (iInf_le _ 5).trans (iInf_le
      (fun r : {r : FiniteQuantumPolicy 4 5 // FiniteActionMoments σ r.toNonSignaling} =>
        policyCost σ t r.1.toNonSignaling) q)
  exact ⟨hn, hh.trans_lt hc⟩

noncomputable def actualGain (σ : ℝ) (v : ℝ → ℝ≥0∞) : ℝ → ℝ :=
  normalizedGain (fun t => (affineValue 4 σ t).toReal) (fun t => (v t).toReal)
    (firstGainScale (gaussianScalarMaximum σ) σ)

private theorem lt_of_real_lt {a b : ℝ≥0∞} (ha : a ≠ ⊤) (h : a.toReal < b.toReal) : a < b := by
  by_contra! hn
  exact (not_le_of_gt h) (ENNReal.toReal_mono ha hn)

/-- Pointwise version of the final implication. Its hypotheses record which
asymptotic *model* estimates are still needed. The left quantum witness is
a concrete family on the same state. No quantum attainment is assumed. -/
theorem trichotomy_from_model_estimates {σ : ℝ} (hσ : 1 / 2 < σ)
    (hcode : sphericalCodeNumber 4 (signalRadius σ) = 24)
    (hclass : ClassicalFirstGainTarget 4 σ)
    {m z : ℝ} (hobj : 24 * gaussianScalarMaximum σ < cellObjective σ m z)
    {ρ : QuantumMatrix 5} (p : ℝ → FiniteQuantumPolicy 4 5)
    (hp : ∀ᶠ t in cheapLimit, (p t).rho = ρ ∧ FiniteActionMoments σ (p t).toNonSignaling)
    (hl : GainLower cheapLimit
      (actualGain σ (fun t => policyCost σ t (p t).toNonSignaling))
      (cellObjective σ m z / gaussianScalarMaximum σ))
    {u v : ℝ} (hu : GainUpper cheapLimit (actualGain σ (quantumValue 4 σ)) u)
    (hv : GainLower cheapLimit (actualGain σ (nonsignalingValue 4 σ)) v) (huv : u < v) :
    ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
      nonsignalingValue 4 σ t < quantumValue 4 σ t ∧
        ∃ q : FiniteQuantumPolicy 4 5, q.rho = ρ ∧ FiniteActionMoments σ q.toNonSignaling ∧
          policyCost σ t q.toNonSignaling < deterministicValue 4 σ t := by
  have hpos := (gaussianScalarMaximum_spec hσ).1
  have hs := firstGainScale_eventually_pos (σ := σ) hpos
  have hgap : (sphericalCodeNumber 4 (signalRadius σ) : ℝ) <
      cellObjective σ m z / gaussianScalarMaximum σ := by
    rw [hcode, Nat.cast_ofNat]
    exact (lt_div_iff₀ hpos).mpr hobj
  unfold ClassicalFirstGainTarget at hclass
  unfold actualGain at hl hu hv
  have hqc := eventually_cost_lt_of_gain_gap hs hl (gainUpper_of_tendsto hclass) hgap
  have hnq := eventually_cost_lt_of_gain_gap hs hv hu huv
  apply eventually_cheapLimit_iff.mp
  filter_upwards [hp,hqc,hnq] with t hpt hc hn
  exact ⟨lt_of_real_lt (nonsignalingValue_lt_top 4 σ t).ne hn, p t, hpt.1, hpt.2,
    lt_of_real_lt (policyCost_finite_of_moments hpt.2).ne hc⟩

#print axioms fixedFive_implies_strict
#print axioms trichotomy_from_model_estimates
end Journal.Gaussian
