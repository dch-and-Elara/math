import ComparisonBound.Absorption
import Gaussian.Stationary
import Gaussian.RareRate

namespace Journal.SourceDecay

open Gaussian Gaussian.Threshold ComparisonBound Filter MeasureTheory Set
open scoped Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

noncomputable section

private def slopeBound (σ : ℝ) : ℝ := 2 * (1 + 4 * σ^2)

private def beta (σ t : ℝ) : ℝ := Posterior.gain (affineSlope σ t * σ)

private def envelope (d : ℕ) (K R : ℝ) : ℝ :=
  163840 * fourthMoment d * K * (R^6 * Real.exp (-(5/16 : ℝ) * R^2))

private theorem fourthMoment_nonneg (d : ℕ) : 0 ≤ fourthMoment d :=
  integral_nonneg fun _ => by positivity

private theorem envelope_limit (d : ℕ) (K : ℝ) :
    Tendsto (envelope d K) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    3 (5/16) (by norm_num : (0 : ℝ) < 5/16)).comp
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hr (R : ℝ) : (R^2)^(3:ℝ) = R^6 := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  have h' : Tendsto (fun R : ℝ => R^6 * Real.exp (-(5/16 : ℝ) * R^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hr] using h
  change Tendsto (fun R => 163840 * fourthMoment d * K *
    (R^6 * Real.exp (-(5/16 : ℝ) * R^2))) atTop (𝓝 0)
  simpa only [mul_zero] using h'.const_mul (163840 * fourthMoment d * K)

private theorem real_tariff_power (R p : ℝ) :
    tariff R ^ p = Real.exp (-(p/2) * R^2) := by
  rw [tariff, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

private theorem gaussian_exponential_ratio {R t : ℝ} (htR : tariff R = t) :
    Real.exp ((R/4)^2) * t^2 / (t * t^(1/4 : ℝ)) = Real.exp (-(5/16 : ℝ) * R^2) := by
  rw [← htR, real_tariff_power R (1/4)]
  unfold tariff
  rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
  congr 1
  ring

/-- Uniform polynomial-times-exponential bound after inserting the actual
clipping radius and Young parameter. -/
private theorem gaussian_scaled_bound (d : ℕ) {t R K X : ℝ}
    (hR : 1 ≤ R) (htR : tariff R = t) (hX0 : 0 ≤ X) (hX : X ≤ K * R^2 * t^2) :
    gaussianConstant d (R/4) * X / (t * t^(1/4 : ℝ)) ≤ envelope d K R := by
  have ht : 0 < t := htR ▸ Real.exp_pos _
  have h4 : 1 ≤ R^4 := one_le_pow₀ hR
  have hpoly : 1 + (R/4)^4 ≤ 2 * R^4 := by
    have he : (R/4)^4 = R^4 / 256 := by ring
    rw [he]
    linarith
  have hC : gaussianConstant d (R/4) ≤ 81920 * fourthMoment d * (2 * R^4) *
      Real.exp ((R/4)^2) := by
    unfold gaussianConstant
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpoly (mul_nonneg (by norm_num) (fourthMoment_nonneg d)))
      (Real.exp_pos _).le
  calc
    _ ≤ (81920 * fourthMoment d * (2 * R^4) * Real.exp ((R/4)^2)) *
        (K * R^2 * t^2) / (t * t^(1/4 : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul hC hX hX0
        (by have := fourthMoment_nonneg d; positivity)) (by positivity)
    _ = (163840 * fourthMoment d * K) * (R^6 *
        (Real.exp ((R/4)^2) * t^2 / (t * t^(1/4 : ℝ)))) := by ring
    _ = envelope d K R := by rw [gaussian_exponential_ratio htR, envelope]

private theorem action_weight_le (σ : ℝ) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    beta σ t ^ 2 + affineSlope σ t ^ 2 * L ≤ (σ^2 + L) * slopeBound σ ^ 2 * t^2 := by
  let a := affineSlope σ t
  let b := beta σ t
  have ha := affineSlope_linear_bound σ ht
  have ha2 : a^2 ≤ slopeBound σ ^ 2 * t^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ha.1 ha.2 2
  have hv : 0 < Posterior.variance (a * σ) := Posterior.variance_pos _
  have hb0 : 0 ≤ b := div_nonneg (sq_nonneg _) hv.le
  have hb1 : b ≤ 1 := (div_le_iff₀ hv).mpr (by unfold Posterior.variance; linarith)
  have hb2 : b ≤ a^2 * σ^2 := by
    unfold b beta Posterior.gain
    change (a * σ)^2 / Posterior.variance (a * σ) ≤ _
    rw [mul_pow]
    exact div_le_self (by positivity) (by unfold Posterior.variance; linarith [sq_nonneg (a * σ)])
  have hb : b^2 ≤ a^2 * σ^2 := by
    have h := mul_le_mul_of_nonneg_right hb1 hb0
    rw [← pow_two, one_mul] at h
    exact h.trans hb2
  calc
    _ ≤ a^2 * σ^2 + a^2 * L := add_le_add_left hb _
    _ = a^2 * (σ^2 + L) := by ring
    _ ≤ (slopeBound σ ^ 2 * t^2) * (σ^2 + L) :=
      mul_le_mul_of_nonneg_right ha2 (add_nonneg (sq_nonneg _) hL)
    _ = _ := by ring

private theorem cheap_eventually : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
  eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht1 => ⟨ht, ht1⟩⟩

private theorem actual_R_large : ∀ᶠ t in cheapLimit, 1 ≤ observationScale t :=
  observationScale_tendsto.eventually (eventually_ge_atTop 1)

/-- Every fixed squared-norm cutoff of size cR² eventually satisfies the
absorption threshold with the slopes and clipping parameters of the paper. -/
theorem sourceCutoff_actual_eventually (d : ℕ) (σ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ t in cheapLimit,
      gaussianConstant d (observationScale t / 4) *
        (Posterior.gain (affineSlope σ t * σ)^2 +
          affineSlope σ t ^ 2 * (c * observationScale t ^ 2)) ≤
        t * t^(1/4 : ℝ) / 2 := by
  let K := (σ^2 + c) * slopeBound σ ^ 2
  have hlim := (envelope_limit d K).comp observationScale_tendsto
  have hs := hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  filter_upwards [cheap_eventually, actual_R_large, hs] with t ht hR hz
  let R := observationScale t
  let X := beta σ t ^ 2 + affineSlope σ t ^ 2 * (c * R^2)
  have hX0 : 0 ≤ X := by unfold X; positivity
  have hR2 : 1 ≤ R^2 := one_le_pow₀ hR
  have hXR : σ^2 + c * R^2 ≤ (σ^2 + c) * R^2 := by
    rw [add_mul]
    exact add_le_add_left (le_mul_of_one_le_right (sq_nonneg _) hR2) _
  have hX : X ≤ K * R^2 * t^2 := by
    calc
      _ ≤ (σ^2 + c * R^2) * slopeBound σ ^ 2 * t^2 :=
        action_weight_le σ ht.1 (mul_nonneg hc (sq_nonneg _))
      _ ≤ ((σ^2 + c) * R^2) * slopeBound σ ^ 2 * t^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXR (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by unfold K; ring
  have henv := gaussian_scaled_bound d hR (tariff_observationScale ht.1 ht.2.le) hX0 hX
  have hz' : envelope d K R < 1/2 := hz
  have hp : 0 < t * t^(1/4 : ℝ) := mul_pos ht.1 (Real.rpow_pos_of_pos ht.1 _)
  have h := (div_le_iff₀ hp).mp (henv.trans hz'.le)
  change gaussianConstant d (R/4) * X ≤ _
  linarith only [h]

private theorem sourceTailCost_nonneg (d : ℕ) (σ t a b h ε : ℝ) (hε : 0 ≤ ε) :
    0 ≤ sourceTailCost d σ t a b h ε := by
  unfold sourceTailCost
  exact mul_nonneg (div_nonneg (mul_nonneg (gaussianConstant_nonneg d h) (sq_nonneg _)) hε)
    (integral_nonneg fun _ => by positivity)

/-- The actual source-tail correction is little-oh of the rare-mode cost scale
for the affine reference slope, posterior gain and the stated clipping choice. -/
theorem sourceTailCost_tendsto (d : ℕ) (σ : ℝ) :
    Tendsto (fun t => sourceTailCost d σ t (affineSlope σ t)
      (Posterior.gain (affineSlope σ t * σ)) (observationScale t / 4) (t^(1/4 : ℝ)) /
        (t * rareMassScale σ t)) cheapLimit (𝓝 0) := by
  obtain ⟨ρ, hρ, M, hM, hbound⟩ := sourceTailCost_exp_bound d σ
  let c := (rareSlope σ ^ 2 + 2) / ρ
  have hc : 0 ≤ c := by unfold c; positivity
  have hexp : rareSlope σ ^ 2 / 2 < ρ * c / 2 := by
    have he : ρ * c / 2 = rareSlope σ ^ 2 / 2 + 1 := by
      unfold c
      field_simp
    rw [he]
    linarith
  let K := (σ^2 + 2 / ρ) * slopeBound σ ^ 2
  have hlim := (((envelope_limit d K).const_mul M).mul
    (exp_ratio_zero (σ := σ) hexp)).comp observationScale_tendsto
  simp only [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [cheap_eventually, actual_R_large] with t ht hR
    have hP : 0 < rareMassScale σ t := sourceMass_pos σ (zero_lt_one.trans_le hR)
    exact div_nonneg (sourceTailCost_nonneg d σ t _ _ _ _ (Real.rpow_pos_of_pos ht.1 _).le) (mul_nonneg ht.1.le hP.le)
  filter_upwards [cheap_eventually, actual_R_large, sourceCutoff_actual_eventually d σ hc] with t ht hR hcut
  let R := observationScale t
  let a := affineSlope σ t
  let b := beta σ t
  let ε := t^(1/4 : ℝ)
  let P := rareMassScale σ t
  let W := b^2 + 2 * a^2 / ρ
  let E := Real.exp (-(ρ * (c * R^2) / 2))
  have hε : 0 < ε := Real.rpow_pos_of_pos ht.1 _
  have hP : 0 < P := sourceMass_pos σ (zero_lt_one.trans_le hR)
  have hW0 : 0 ≤ W := by unfold W; positivity
  have hW : W ≤ K * t^2 := by
    have hw := action_weight_le σ ht.1 (show 0 ≤ 2 / ρ by positivity)
    change b^2 + a^2 * (2 / ρ) ≤ K * t^2 at hw
    convert hw using 1
    unfold W
    ring
  have hX : (R/4)^2 * W ≤ K * R^2 * t^2 := by
    have hs : (R/4)^2 ≤ R^2 := by nlinarith only [sq_nonneg R]
    calc
      _ ≤ R^2 * (K * t^2) := mul_le_mul hs hW hW0 (sq_nonneg _)
      _ = _ := by ring
  have henv := gaussian_scaled_bound d hR (tariff_observationScale ht.1 ht.2.le)
    (mul_nonneg (sq_nonneg (R/4)) hW0) hX
  have htail := hbound t a b (R/4) ε (c*R^2) hε hcut
  have hE : E = Real.exp (-(ρ*c/2) * R^2) := by
    unfold E
    congr 1
    ring
  change sourceTailCost d σ t a b (R/4) ε / (t * P) ≤
    M * envelope d K R * (Real.exp (-(ρ*c/2) * R^2) / sourceMass σ R)
  rw [← hE, sourceMass_eq]
  calc
    _ ≤ (gaussianConstant d (R/4) * (R/4)^2 / ε * (W * M * E)) / (t * P) :=
      div_le_div_of_nonneg_right htail (mul_nonneg ht.1.le hP.le)
    _ = M * (gaussianConstant d (R/4) * ((R/4)^2 * W) / (t * ε)) * (E / P) := by
      field_simp [hε.ne', ht.1.ne', hP.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left henv hM)
      (div_nonneg (Real.exp_pos _).le hP.le)

end

#print axioms sourceCutoff_actual_eventually
#print axioms sourceTailCost_tendsto

end Journal.SourceDecay
