import RateBridge.Asymptotics
import Gaussian.Crossing

namespace Journal.GainExponent

open Gaussian Gaussian.Threshold RateBridge Filter Set
open scoped Topology

private theorem cheap_eventually_pos : ∀ᶠ t in cheapLimit, 0 < t :=
  eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩

/-- The source rate at the crossing radius is the rare-mass exponent. -/
theorem crossing_source_exponent {σ : ℝ} (hσ : 1 / 2 < σ) :
    (signalRadius σ / 2) ^ 2 / σ ^ 2 = rareSlope σ ^ 2 := by
  have hσ₀ : 0 < σ := by linarith
  rw [← sourceSlope_height]
  field_simp [hσ₀.ne']

/-- Choose a positive source exponent strictly below the subcritical
radius rate while keeping the desired exponent slack at the crossing. -/
theorem exists_subcritical_exponent {σ η : ℝ} (hσ : 1 / 2 < σ) (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∃ ξ > (0 : ℝ),
      1 ≤ signalRadius σ / 2 - ε ∧
      ξ < (signalRadius σ / 2 - ε) ^ 2 / σ ^ 2 ∧ rareSlope σ ^ 2 - η < ξ := by
  let A := signalRadius σ / 2
  let α := rareSlope σ ^ 2
  have hσ₀ : 0 < σ := by linarith
  have hσ₂ : 0 < σ ^ 2 := by positivity
  have hA : 1 < A := by dsimp [A]; linarith [signalRadius_gt_two hσ]
  have hα : 0 < α := pow_pos (rareSlope_pos hσ) _
  have hrate : A ^ 2 / σ ^ 2 = α := crossing_source_exponent hσ
  let ξ := (max 0 (α - η) + α) / 2
  have hmax : max 0 (α - η) < α := max_lt hα (sub_lt_self α hη)
  have hξ₀ : 0 < ξ := by dsimp [ξ]; linarith [le_max_left (0 : ℝ) (α - η)]
  have hξ₁ : ξ < α := by dsimp [ξ]; linarith
  have hξ₂ : α - η < ξ := by dsimp [ξ]; linarith [le_max_right (0 : ℝ) (α - η)]
  have hx : (σ * Real.sqrt ξ) ^ 2 < A ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hξ₀.le, mul_comm (σ ^ 2)]
    exact (lt_div_iff₀ hσ₂).mp (hrate.symm ▸ hξ₁)
  let B := max 1 (σ * Real.sqrt ξ)
  have hB : B < A := max_lt hA ((sq_lt_sq₀ (by positivity) (by linarith)).mp hx)
  let ε := (A - B) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hB)
  have hBA : B < A - ε := by dsimp [ε]; linarith
  have hL : 1 ≤ A - ε := (le_max_left _ _).trans hBA.le
  refine ⟨ε, hε, ξ, hξ₀, hL, ?_, hξ₂⟩
  have hs : σ * Real.sqrt ξ < A - ε := (le_max_right _ _).trans_lt hBA
  have hsq := (sq_lt_sq₀ (show 0 ≤ σ * Real.sqrt ξ by positivity)
    (show 0 ≤ A - ε by linarith)).mpr hs
  rw [mul_pow, Real.sq_sqrt hξ₀.le, mul_comm (σ ^ 2)] at hsq
  exact (lt_div_iff₀ hσ₂).mpr hsq

/-- Uniform scalar implication after the upper bound on the discarded
budget has been proved. -/
theorem eventually_le_rareMassScale_rpow_neg_of_le_mul_sq (σ : ℝ) {η ξ C : ℝ}
    (hgap : rareSlope σ ^ 2 - η < ξ) :
    ∀ᶠ t in cheapLimit, ∀ q : ℝ, 0 ≤ q →
      q * observationScale t ^ 2 ≤ C * t ^ ξ →
      q ≤ rareMassScale σ t * t ^ (-η) := by
  let α := rareSlope σ ^ 2
  let κ := (ξ - (α - η)) / 2
  have hκ : 0 < κ := half_pos (sub_pos.mpr hgap)
  let b := α + κ - η
  have hξb : b < ξ := by dsimp [b, κ] at *; linarith
  have hsmall := (rpow_mul_observationScale_pow_tendsto (sub_pos.mpr hξb) 0).const_mul C
  simp only [pow_zero, mul_one, mul_zero] at hsmall
  filter_upwards [cheap_eventually_pos,
    observationScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ)),
    rareMassScale_eventually_rpow_bounds σ hκ,
    hsmall.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))]
    with t ht hR hP hC
  intro q hq hbudget
  have hR₂ : 1 ≤ observationScale t ^ 2 := by nlinarith [sq_nonneg (observationScale t - 1)]
  have hC' : C * t ^ (ξ - b) ≤ 1 := le_of_lt hC
  calc
    q ≤ q * observationScale t ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hR₂ hq
    _ ≤ C * t ^ ξ := hbudget
    _ = (C * t ^ (ξ - b)) * t ^ b := by
      rw [mul_assoc, ← Real.rpow_add ht, sub_add_cancel]
    _ ≤ t ^ b := mul_le_of_le_one_left (Real.rpow_nonneg ht.le _) hC'
    _ = t ^ (α + κ) * t ^ (-η) := by
      rw [show b = (α + κ) + -η from sub_eq_add_neg _ _, Real.rpow_add ht]
    _ ≤ rareMassScale σ t * t ^ (-η) :=
      mul_le_mul_of_nonneg_right hP.1 (Real.rpow_nonneg ht.le _)

/-- The radius and exponent choices precede the choice of the budget constant. -/
theorem exists_subcritical_power_bridge {σ η : ℝ} (hσ : 1 / 2 < σ) (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∃ ξ > (0 : ℝ), 1 ≤ signalRadius σ / 2 - ε ∧
      ξ < (signalRadius σ / 2 - ε) ^ 2 / σ ^ 2 ∧
      ∀ C > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ q : ℝ, 0 ≤ q →
        q * observationScale t ^ 2 ≤ C * t ^ ξ →
        q ≤ rareMassScale σ t * t ^ (-η) := by
  obtain ⟨ε, hε, ξ, hξ, hL, hrate, hgap⟩ := exists_subcritical_exponent hσ hη
  exact ⟨ε, hε, ξ, hξ, hL, hrate, fun _ _ =>
    eventually_le_rareMassScale_rpow_neg_of_le_mul_sq σ hgap⟩

/-- A positive power of the tariff absorbs a smaller negative power and
any fixed power of the observation scale. -/
theorem eventually_mul_rpow_pow_le_of_le (σ : ℝ) {η v δ : ℝ}
    (hgap : η < v) (N : ℕ) (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, ∀ q : ℝ, q ≤ rareMassScale σ t * t ^ (-η) →
      q * t ^ v * observationScale t ^ N ≤ δ * rareMassScale σ t := by
  have hlim := rpow_mul_observationScale_pow_tendsto (sub_pos.mpr hgap) N
  filter_upwards [cheap_eventually_pos, rareMassScale_eventually_pos σ,
    observationScale_tendsto.eventually (eventually_ge_atTop (0 : ℝ)),
    hlim.eventually (Iio_mem_nhds hδ)] with t ht hP hR hsmall
  intro q hq
  have hsmall' : t ^ (v - η) * observationScale t ^ N ≤ δ := le_of_lt hsmall
  calc
    _ ≤ rareMassScale σ t * t ^ (-η) * t ^ v * observationScale t ^ N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg ht.le _))
        (pow_nonneg hR _)
    _ = (t ^ (v - η) * observationScale t ^ N) * rareMassScale σ t := by
      rw [sub_eq_add_neg, add_comm v, Real.rpow_add ht]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall' hP.le

/-- Scalar-function form of the all-positive-exponents hypothesis. -/
theorem eventually_mul_rpow_pow_le (σ : ℝ) (q : ℝ → ℝ)
    (hupper : ∀ η > (0 : ℝ), ∀ᶠ t in cheapLimit, q t ≤ rareMassScale σ t * t ^ (-η))
    {v : ℝ} (hv : 0 < v) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, q t * t ^ v * observationScale t ^ N ≤ δ * rareMassScale σ t := by
  have hhalf : v / 2 < v := by linarith
  filter_upwards [hupper (v / 2) (half_pos hv),
    eventually_mul_rpow_pow_le_of_le σ hhalf N hδ] with t hq h
  exact h (q t) hq

end Journal.GainExponent
