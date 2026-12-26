import Gaussian.RadiusMiss

namespace Journal.Gaussian
open Threshold MeasureTheory Filter Set
open scoped Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

/-- A receiver clipping radius valid at each fixed source scale. -/
noncomputable def clipMultiple (σ : ℝ) := 2 * (2 + |rareSlope σ|)

theorem clipMultiple_pos (σ : ℝ) : 0 < clipMultiple σ := by
  unfold clipMultiple
  positivity

theorem clip_noise_negligible (d : ℕ) (σ : ℝ) :
    Tendsto (fun t =>
      (4 * ∫ n in {x : Signal d | clipMultiple σ * observationScale t ≤ ‖x‖},
        ‖n‖^2 ∂sourceLaw d 1) / (t * rareMassScale σ t)) cheapLimit (𝓝 0) := by
  let k := 2 + |rareSlope σ|
  have hk : 0 < k := by unfold k; positivity
  have hδ : rareSlope σ ^ 2 / 2 < (k^2 - 1)/2 := by
    unfold k
    nlinarith [sq_abs (rareSlope σ),abs_nonneg (rareSlope σ)]
  have hm := negligible_noise_moment (fun R => {x : Signal d | 2 * R ≤ ‖x‖})
    (radial_miss_limit d (by norm_num : (1:ℝ) < 2))
  have hu : Tendsto (fun R : ℝ => k * R) atTop atTop :=
    tendsto_id.const_mul_atTop hk
  have h := (((hm.comp hu).mul (exp_ratio_zero hδ)).const_mul 4).comp observationScale_tendsto
  simp only [mul_zero] at h
  apply h.congr'
  have hn : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht' => ⟨ht,ht'⟩⟩
  filter_upwards [hn] with t ht
  have he : Real.exp (-((k^2-1)/2) * (observationScale t)^2) =
      tariff (k * observationScale t) / t := by
    have hh := tariff_observationScale ht.1 ht.2.le
    calc
      _ = tariff (k * observationScale t) / tariff (observationScale t) := by
        unfold tariff
        rw [← Real.exp_sub]
        congr 1
        ring
      _ = _ := by rw [hh]
  simp only [Function.comp_apply,he,sourceMass_eq,← mul_assoc (2:ℝ) k,
    show 2 * k = clipMultiple σ from rfl]
  have ht0 : tariff (k * observationScale t) ≠ 0 := (Real.exp_pos _).ne'
  have ht1 := ht.1
  have hr : 0 < observationScale t := Real.sqrt_pos.2 (mul_pos (by norm_num)
    (Real.log_pos ((lt_div_iff₀ ht1).mpr (by simpa using ht.2))))
  have hP : 0 < rareMassScale σ t := sourceMass_pos σ hr
  field_simp
  exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'

#print axioms clip_noise_negligible
end Journal.Gaussian
