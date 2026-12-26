import Gaussian.NearGain
import Threshold.ScalarComparison
import ExactSteering.Basic

namespace Journal.QuantumConclusion

open Gaussian Gaussian.Threshold ExactSteering Filter
open scoped Topology BigOperators MatrixOrder ComplexOrder

/-- The uniform estimate for the physical finite quantum policies, with the
weight on the entire gain and the additive slack on the rare-event scale. -/
def WeightedNearBound (d : ℕ) (σ U : ℝ) : Prop :=
  ∀ γ > (0 : ℝ), ∀ ω > (0 : ℝ), ω < 1 →
    ∀ u > weightedScalarMaximum σ ω, ∀ δ > (0 : ℝ), ∀ᶠ t in cheapLimit,
      ∀ (n : ℕ) (p : FiniteQuantumPolicy d n), NearGain σ γ t p.toNonSignaling →
        ω * ((affineValue d σ t).toReal - (policyCost σ t p.toNonSignaling).toReal) ≤
          (U * u + δ) * (t * rareMassScale σ t)

/-- The exact-steering converse, stated for the physical quantum infimum. -/
def QuantumBound : Prop :=
  ∀ (d : ℕ) (σ : ℝ), 1 / 2 < σ → ∀ D > (0 : ℝ), signalRadius σ * D < 2 →
    ∀ U : ℝ, ExactBound.{0, 0} d D U →
      GainUpper cheapLimit (relativeGain d σ (quantumValue d σ)) U

private theorem exactBound_nonneg {d : ℕ} {D U : ℝ}
    (h : ExactBound.{0, 0} d D U) : 0 ≤ U := by
  unfold ExactBound at h
  have he := h (I := Fin 0) (n := Fin 1) Fin.elim0 1 Fin.elim0
    (fun i => i.elim0) Matrix.PosSemidef.one (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0)
  simpa [Matrix.trace, Fin.sum_univ_one] using he

private theorem exists_weighted_slack {σ U k : ℝ} (hσ : 1 / 2 < σ)
    (hU : 0 ≤ U) (hk : U < k) :
    ∃ ω > (0 : ℝ), ω < 1 ∧ ∃ u > weightedScalarMaximum σ ω, ∃ δ > (0 : ℝ),
      U * u + δ ≤ k * ω * gaussianScalarMaximum σ := by
  have hlim : Tendsto (fun s => U * (weightedScalarMaximum σ (1 - s) /
      ((1 - s) * gaussianScalarMaximum σ))) cheapLimit (𝓝 U) := by
    simpa only [mul_one] using
      (tendsto_const_nhds (x := U)).mul (quantumScalarComparisonFactor_tendsto hσ)
  obtain ⟨ε, hε, hsmall⟩ := eventually_cheapLimit_iff.mp ((tendsto_order.mp hlim).2 k hk)
  let s := min ε 1 / 2
  have hs : 0 < s := div_pos (lt_min hε zero_lt_one) (by norm_num)
  have hsε : s < ε := (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_left _ _)
  have hs1 : s < 1 := (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_right _ _)
  let ω := 1 - s
  have hω : 0 < ω := sub_pos.mpr hs1
  have hden := mul_pos hω (gaussianScalarMaximum_spec hσ).1
  have hlt : U * weightedScalarMaximum σ ω < k * (ω * gaussianScalarMaximum σ) := by
    apply (div_lt_iff₀ hden).mp
    rw [mul_div_assoc]
    exact hsmall s hs hsε
  let gap := k * (ω * gaussianScalarMaximum σ) - U * weightedScalarMaximum σ ω
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hfac : 0 < U + 1 := by linarith
  let δ := gap / (2 * (U + 1))
  have hδ : 0 < δ := div_pos hgap (mul_pos (by norm_num) hfac)
  refine ⟨ω, hω, by dsimp [ω]; linarith, weightedScalarMaximum σ ω + δ,
    lt_add_of_pos_right _ hδ, δ, hδ, ?_⟩
  have hproduct : (U + 1) * δ = gap / 2 := by
    dsimp only [δ]
    field_simp [hfac.ne']
  dsimp only [gap] at hproduct hgap
  linarith only [hproduct, hgap]

/-- Remove the scalar weight and pass from the uniform finite-policy estimate
to the normalized gain of the quantum infimum. -/
theorem quantumUpper_of_weighted_near {d : ℕ} {σ U : ℝ} (hσ : 1 / 2 < σ)
    (hU : 0 ≤ U) (h : WeightedNearBound d σ U) :
    GainUpper cheapLimit (relativeGain d σ (quantumValue d σ)) U := by
  apply quantumUpper_of_bounded hσ hU
  apply bounded_of_near hσ hU
  intro k hk γ hγ
  obtain ⟨ω, hω, hω1, u, hu, δ, hδ, hcoeff⟩ := exists_weighted_slack hσ hU hk
  have hscale : ∀ᶠ t in cheapLimit, 0 < t * rareMassScale σ t := by
    simpa only [firstGainScale, one_mul] using
      (firstGainScale_eventually_pos (σ := σ) zero_lt_one)
  filter_upwards [h γ hγ ω hω hω1 u hu δ hδ, hscale] with t ht hpos
  rintro _ ⟨n, p, rfl⟩ hp
  apply (mul_le_mul_iff_right₀ hω).mp
  calc
    ω * ((affineValue d σ t).toReal - (policyCost σ t p.toNonSignaling).toReal)
        ≤ (U * u + δ) * (t * rareMassScale σ t) := ht n p hp
    _ ≤ (k * ω * gaussianScalarMaximum σ) * (t * rareMassScale σ t) :=
      mul_le_mul_of_nonneg_right hcoeff hpos.le
    _ = ω * (k * firstGainScale (gaussianScalarMaximum σ) σ t) := by
      unfold firstGainScale
      ring

/-- Assemble the abstract converse from the weighted estimate at each exact
steering cutoff and coefficient. -/
theorem quantum_bound_of_weighted_near
    (h : ∀ (d : ℕ) (σ : ℝ), 1 / 2 < σ → ∀ D > (0 : ℝ), signalRadius σ * D < 2 →
      ∀ U : ℝ, ExactBound.{0, 0} d D U → WeightedNearBound d σ U) : QuantumBound := by
  intro d σ hσ D hD hmargin U hExact
  exact quantumUpper_of_weighted_near hσ (exactBound_nonneg hExact)
    (h d σ hσ D hD hmargin U hExact)

end Journal.QuantumConclusion
