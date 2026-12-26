import Gaussian.GaussianModel
import Threshold.Profiles

namespace Journal.Window

open Journal.Gaussian Journal.Gaussian.Threshold Filter
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

variable {d : ℕ}

/-- Uniform likelihood factor at displacement at most δ and observation
distance at most L from the mode centre. -/
def likelihoodFactor (L δ : ℝ) : ℝ := Real.exp (-(L * δ + δ ^ 2 / 2))

theorem likelihoodFactor_pos (L δ : ℝ) : 0 < likelihoodFactor L δ := Real.exp_pos _

theorem likelihoodFactor_le_one {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) :
    likelihoodFactor L δ ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (add_nonneg (mul_nonneg hL hδ) (by positivity))

theorem likelihood_shift_lower {L δ : ℝ} {c u y : Signal d}
    (hy : ‖y - c‖ ≤ L) (hu : ‖u - c‖ ≤ δ) :
    ENNReal.ofReal (likelihoodFactor L δ) * noiseLikelihood (y - c) ≤
      noiseLikelihood (y - u) := by
  have hL := (norm_nonneg _).trans hy
  have htri : ‖y - u‖ ≤ ‖y - c‖ + ‖u - c‖ := by
    have h := norm_sub_le (y - c) (u - c)
    rwa [show y - c - (u - c) = y - u by abel] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcross : ‖y - c‖ * ‖u - c‖ ≤ L * δ :=
    mul_le_mul hy hu (norm_nonneg _) hL
  have husq := pow_le_pow_left₀ (norm_nonneg _) hu 2
  unfold noiseLikelihood likelihoodFactor
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_div_assoc, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith only [hsq, hcross, husq])) (by positivity))

/-- Clip the longitudinal receiver action to the segment from zero to h. -/
def clippedProjection (e : Signal d) (h : ℝ) (v : Signal d) : ℝ :=
  min h (max 0 ⟪e, v⟫)

private theorem inner_le_norm_unit {e z : Signal d} (he : ‖e‖ = 1) :
    ⟪e, z⟫ ≤ ‖z‖ :=
  (le_abs_self _).trans (by simpa only [he, one_mul] using abs_real_inner_le_norm e z)

theorem clippedProjection_sq_le {e : Signal d} (he : ‖e‖ = 1) {h : ℝ} (hh : 0 ≤ h)
    (v : Signal d) : clippedProjection e h v ^ 2 ≤ ‖v‖ ^ 2 := by
  unfold clippedProjection
  exact pow_le_pow_left₀ (le_min hh (le_max_left _ _))
    ((min_le_right _ _).trans (max_le (norm_nonneg v) (inner_le_norm_unit he))) 2

theorem clippedProjection_tracking_sq_le {e : Signal d} (he : ‖e‖ = 1)
    {H δ : ℝ} {u : Signal d} (hu : ‖u - H • e‖ ≤ δ) (v : Signal d) :
    (H - δ - clippedProjection e (H - δ) v) ^ 2 ≤ ‖u - v‖ ^ 2 := by
  let a := H - δ
  let k := clippedProjection e a v
  have hcenter : ⟪e, H • e⟫ = H := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hp : a ≤ ⟪e, u⟫ := by
    have ht : ⟪e, H • e - u⟫ ≤ δ :=
      (inner_le_norm_unit he).trans ((norm_sub_rev _ _).trans_le hu)
    rw [inner_sub_right, hcenter] at ht
    dsimp [a]
    linarith only [ht]
  have hk : 0 ≤ a - k := sub_nonneg.mpr (min_le_left _ _)
  refine pow_le_pow_left₀ hk ?_ 2
  by_cases hv : a ≤ ⟪e, v⟫
  · have hv' : a ≤ max 0 ⟪e, v⟫ := hv.trans (le_max_right _ _)
    simp only [k, clippedProjection, min_eq_left hv', sub_self]
    exact norm_nonneg _
  · have hv' : ⟪e, v⟫ ≤ k := le_min (le_of_lt (lt_of_not_ge hv)) (le_max_right _ _)
    calc
      a - k ≤ ⟪e, u⟫ - ⟪e, v⟫ := sub_le_sub hp hv'
      _ = ⟪e, u - v⟫ := (inner_sub_right _ _ _).symm
      _ ≤ ‖u - v‖ := inner_le_norm_unit he

/-- The uniform factor tends to one for an O(R) window and a t^ζ
neighbourhood, with ζ strictly positive. -/
theorem likelihoodFactor_cheapLimit (K : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (fun t => likelihoodFactor (K * observationScale t) (t ^ ζ))
      cheapLimit (𝓝 1) := by
  have ht : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ hp hl => ⟨hp, hl⟩⟩
  have href := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (ζ / 2)
    (half_pos hζ)).comp observationScale_tendsto
  have href' : Tendsto (fun t => observationScale t * Real.exp (-(ζ / 2) * observationScale t))
      cheapLimit (𝓝 0) := by simpa only [Function.comp_def, Real.rpow_one] using href
  have hprod : Tendsto (fun t => observationScale t * t ^ ζ) cheapLimit (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ href'
    · filter_upwards [ht] with t ht
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht.1.le _)
    · filter_upwards [ht, observationScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ))]
        with t ht hR
      let R := observationScale t
      have heq : t ^ ζ = Real.exp (-(ζ / 2) * R ^ 2) := by
        rw [show -(ζ / 2) * R ^ 2 = -(R ^ 2) / 2 * ζ by ring, Real.exp_mul]
        exact congrArg (fun x : ℝ => x ^ ζ) (tariff_observationScale ht.1 ht.2.le).symm
      have hquad : R ≤ R ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ R) (by linarith : 0 ≤ R - 1)]
      exact mul_le_mul_of_nonneg_left (heq.le.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hquad (by linarith)))) (by linarith : 0 ≤ R)
  have hpow : Tendsto (fun t : ℝ => t ^ ζ) cheapLimit (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 ζ (Or.inr hζ.le)).tendsto
    rw [Real.zero_rpow hζ.ne'] at hc
    exact hc.comp (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have h := Real.continuous_exp.continuousAt.tendsto.comp ((hprod.const_mul K).add ((hpow.pow 2).div_const 2)).neg
  simpa [Function.comp_def, likelihoodFactor, mul_assoc] using h

#print axioms likelihood_shift_lower
#print axioms clippedProjection_tracking_sq_le
#print axioms likelihoodFactor_cheapLimit

end
end Journal.Window
