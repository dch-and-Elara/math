import NSGain.Witness
import Separation.FractionalRejection

namespace Journal.NSGain

open Gaussian Gaussian.Separation Gaussian.Threshold Fractional Filter MeasureTheory Set
open scoped BigOperators Topology

variable {d n : ℕ}

/-- An omitted plateau either falls outside the strict cutoff or has an
overweight set of competitors at no greater distance. Ties are included. -/
theorem missEvent_subset_radius_union_rejection (w : Weights n) (e : Fin n → Signal d)
    (σ z r R : ℝ) (i : Fin n) :
    missEvent w e σ z r R i ⊆
      {q | r * R ≤ ‖q‖} ∪ weightedRejectionNoise e w.mass i (height σ R z) := by
  intro q hq
  rcases nearestOffers_missed w (ClassicalAchieve.centres e σ z R) (r * R) hq with
    hrad | ⟨S, _, _, hw, hS⟩
  · exact Or.inl (by simpa only [dist_eq_norm, add_sub_cancel_left, Set.mem_ofPred_eq] using hrad)
  · exact Or.inr (mem_weightedRejectionNoise_of_earlier S hS hw)

theorem missEvent_probability_limit (w : Weights n) (e : Fin n → Signal d) {σ r : ℝ}
    (hσ : 1 / 2 < σ) (hr : 1 < r) (he : ∀ j, ‖e j‖ = 1)
    (hpack : ballWeightBound e w.mass (signalRadius σ)) (z : ℝ) (i : Fin n) :
    Tendsto (fun R => R ^ 2 * (sourceLaw d 1).real (missEvent w e σ z r R i) / tariff R)
      atTop (𝓝 0) := by
  classical
  let B (R : ℝ) := weightedRejectionNoise e w.mass i (height σ R z)
  have hB : Tendsto (fun R => R ^ 2 * (sourceLaw d 1).real (B R) / tariff R) atTop (𝓝 0) := by
    apply finite_miss_union (s := rejectionSubsets w.mass i)
      (fun S R => nearerNoise e i S (height σ R z)) B
    · exact Eventually.of_forall fun R => (weightedRejectionNoise_eq_union e w.mass i _).le
    · intro S hS
      simp only [rejectionSubsets, Finset.mem_filter] at hS
      exact nearerNoise_mass_limit hσ he
        (noOpenUnitBall_of_overweight hpack hS.2.2) z
  have h := (radial_miss_limit d hr).add hB
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun R =>
    div_nonneg (mul_nonneg (sq_nonneg R) measureReal_nonneg) (Real.exp_pos _).le) ?_ h
  filter_upwards with R
  rw [← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((measureReal_mono (missEvent_subset_radius_union_rejection w e σ z r R i)
      (measure_ne_top _ _)).trans (measureReal_union_le _ _)) (sq_nonneg _)) (Real.exp_pos _).le

theorem missEvent_integral_limit (w : Weights n) (e : Fin n → Signal d) {σ r : ℝ}
    (hσ : 1 / 2 < σ) (hr : 1 < r) (he : ∀ j, ‖e j‖ = 1)
    (hpack : ballWeightBound e w.mass (signalRadius σ)) (z : ℝ) (i : Fin n) :
    Tendsto (fun R => (∫ q in missEvent w e σ z r R i,
      ClassicalAchieve.missBound (height σ R z) q ∂sourceLaw d 1) / tariff R) atTop (𝓝 0) := by
  have h := missEvent_probability_limit w e hσ hr he hpack z i
  have hsum := ((((plateau_height_limit σ z).pow 2).const_mul 18).mul h).add
    ((negligible_noise_moment _ h).const_mul 2)
  rw [mul_zero, mul_zero, add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  unfold ClassicalAchieve.missBound
  rw [integral_add (integrable_const _) ((source_square_integrable d 1).restrict.const_mul _),
    setIntegral_const, smul_eq_mul, integral_const_mul]
  have ht : 0 < tariff R := Real.exp_pos _
  field_simp

/-- The normalized miss penalty for the actual fractional plateau witness
vanishes at the scale of the leading cheap-control gain. -/
theorem missPenalty_limit (w : Weights n) (e : Fin n → Signal d)
    (he : ∀ i, ‖e i‖ = 1) (hi : Function.Injective e)
    {σ m r : ℝ} (hs : 1 / 2 < σ) (hm : 0 < m) (hr : 1 < r)
    (hpack : ballWeightBound e w.mass (signalRadius σ)) (z : ℝ) (i : Fin n) :
    Tendsto (fun t => missPenalty w e σ m z r t i / (t * rareMassScale σ t))
      cheapLimit (𝓝 0) := by
  have hmass := (ClassicalAchieve.mass_limit e hs hm he hi i).const_mul (w.mass i)
  have hnoise := (missEvent_integral_limit w e hs hr he hpack z i).comp observationScale_tendsto
  have h := hmass.mul hnoise
  rw [mul_zero] at h
  apply h.congr'
  apply eventually_cheapLimit_iff.mpr
  refine ⟨1, zero_lt_one, fun t ht ht1 => ?_⟩
  simp only [Function.comp_def, missPenalty, tariff_observationScale ht ht1.le,
    div_eq_mul_inv, mul_inv]
  ring

end Journal.NSGain
