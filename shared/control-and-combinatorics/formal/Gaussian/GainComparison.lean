
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace Journal.Gaussian

open Filter Set
open scoped Topology

/-- The small-effort limit in r2, with the source variance held fixed. -/
def cheapLimit : Filter ℝ := 𝓝[Set.Ioi 0] 0

/-- The normalized improvement over the optimal affine baseline. -/
noncomputable def normalizedGain (affine value scale : ℝ → ℝ) (t : ℝ) : ℝ :=
  (affine t - value t) / scale t

/-- Every coefficient strictly below this bound is eventually achieved. -/
def GainLower (L : Filter ℝ) (gain : ℝ → ℝ) (bound : ℝ) : Prop :=
  ∀ k < bound, ∀ᶠ t in L, k < gain t

/-- Every coefficient strictly above this bound is eventually an upper bound. -/
def GainUpper (L : Filter ℝ) (gain : ℝ → ℝ) (bound : ℝ) : Prop :=
  ∀ k > bound, ∀ᶠ t in L, gain t < k

/-- A strict separation of normalized coefficients gives strict costs at the same tariff. -/
theorem eventually_cost_lt_of_gain_gap
    {L : Filter ℝ} {affine left right scale : ℝ → ℝ} {upper lower : ℝ}
    (hscale : ∀ᶠ t in L, 0 < scale t)
    (hleft : GainLower L (normalizedGain affine left scale) lower)
    (hright : GainUpper L (normalizedGain affine right scale) upper)
    (hgap : upper < lower) :
    ∀ᶠ t in L, left t < right t := by
  obtain ⟨middle, hupper, hlower⟩ := exists_between hgap
  filter_upwards [hscale, hleft middle hlower, hright middle hupper] with t hs hl hr
  have h := lt_trans hr hl
  change (affine t - right t) / scale t < (affine t - left t) / scale t at h
  linarith [(div_lt_div_iff_of_pos_right hs).mp h]

theorem gainUpper_of_tendsto {L : Filter ℝ} {gain : ℝ → ℝ} {coefficient : ℝ}
    (h : Tendsto gain L (𝓝 coefficient)) : GainUpper L gain coefficient := by
  intro k hk
  exact (tendsto_order.mp h).2 k hk

/-- The two comparisons in r2 §7.4 hold on the same neighborhood of zero. -/
theorem eventually_cost_trichotomy_of_gain_gaps
    {L : Filter ℝ} {affine classical quantum nonsignaling scale : ℝ → ℝ}
    {classicalCoefficient quantumLower quantumUpper nonsignalingLower : ℝ}
    (hscale : ∀ᶠ t in L, 0 < scale t)
    (hclassical : Tendsto (normalizedGain affine classical scale) L (𝓝 classicalCoefficient))
    (hquantumLower : GainLower L (normalizedGain affine quantum scale) quantumLower)
    (hquantumUpper : GainUpper L (normalizedGain affine quantum scale) quantumUpper)
    (hnonsignaling : GainLower L (normalizedGain affine nonsignaling scale) nonsignalingLower)
    (hqc : classicalCoefficient < quantumLower) (hnq : quantumUpper < nonsignalingLower) :
    ∀ᶠ t in L, nonsignaling t < quantum t ∧ quantum t < classical t :=
  (eventually_cost_lt_of_gain_gap hscale hnonsignaling hquantumUpper hnq).and
    (eventually_cost_lt_of_gain_gap hscale hquantumLower (gainUpper_of_tendsto hclassical) hqc)

theorem eventually_cheapLimit_iff {p : ℝ → Prop} :
    (∀ᶠ t in cheapLimit, p t) ↔ ∃ ε > 0, ∀ t, 0 < t → t < ε → p t := by
  change (∀ᶠ t in 𝓝[Set.Ioi 0] (0 : ℝ), p t) ↔ _
  rw [eventually_nhdsWithin_iff]
  constructor
  · intro h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
    refine ⟨ε, hε, fun t ht hlt => ?_⟩
    apply hball _ ht
    simpa [Real.dist_eq, abs_of_pos ht] using hlt
  · rintro ⟨ε, hε, hp⟩
    refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun t ht hpos => ?_⟩
    have htpos : 0 < t := hpos
    exact hp t htpos (by simpa [Real.dist_eq, abs_of_pos htpos] using ht)

#print axioms eventually_cost_trichotomy_of_gain_gaps
#print axioms eventually_cheapLimit_iff

end Journal.Gaussian
