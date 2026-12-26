import Gaussian.RareRate

namespace Journal.BinTail

open Journal.Gaussian Journal.Gaussian.Threshold Filter MeasureTheory
open scoped RealInnerProductSpace

/-- A uniform source-mass bound for sets lying past the indicated physical
projection. The upper bound also holds at zero source mass. -/
theorem eventually_log_sourceMass_halfspace (d : ℕ) {σ δ : ℝ}
    (hσ : 1 / 2 < σ) (hδ : 0 < δ) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ᶠ t in cheapLimit,
      ∀ (e : Signal d) (S : Set (Signal d)), ‖e‖ = 1 →
        (∀ x ∈ S, (signalRadius σ / 2 - 5 * ε) * observationScale t ≤ ⟪e, x⟫) →
        Real.log ((sourceLaw d σ).real S / rareMassScale σ t) ≤ δ * observationScale t ^ 2 := by
  let b := rareSlope σ
  have hb : 0 < b := rareSlope_pos hσ
  have hσ₀ : 0 < σ := by linarith
  let m := min b (δ / (2 * b))
  have hm : 0 < m := lt_min hb (div_pos hδ (mul_pos (by norm_num) hb))
  refine ⟨σ * m / 5, by positivity, ?_⟩
  intro ε _hε hε₀
  let s := 5 * ε / σ
  have hs : s < m := by
    apply (div_lt_iff₀ hσ₀).mpr
    calc
      5 * ε = ε * 5 := mul_comm _ _
      _ < σ * m := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mp hε₀
      _ = m * σ := mul_comm _ _
  have hc : 0 < b - s := sub_pos.mpr (hs.trans_le (min_le_left _ _))
  have hsmall : b * s < δ / 2 := by
    calc
      b * s < b * (δ / (2 * b)) :=
        mul_lt_mul_of_pos_left (hs.trans_le (min_le_right _ _)) hb
      _ = δ / 2 := by field_simp [hb.ne']
  let D := b ^ 2 / 2 + δ / 2
  have hD : (rareSlope σ) ^ 2 / 2 < D := lt_add_of_pos_right _ (half_pos hδ)
  have hexponent : D - (b - s) ^ 2 / 2 ≤ δ := by
    dsimp only [D]
    nlinarith only [hsmall, sq_nonneg s]
  filter_upwards [observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
    observationScale_tendsto.eventually (sourceMass_lower hD)] with t hR hP
  intro e S he hS
  let R := observationScale t
  have hP₀ : 0 < rareMassScale σ t := sourceMass_pos σ hR
  change Real.exp (-D * R ^ 2) ≤ rareMassScale σ t at hP
  have hnorm : ((signalRadius σ / 2 - 5 * ε) * R) / σ = (b - s) * R := by
    rw [← sourceSlope_height σ]
    dsimp only [s, b]
    field_simp
  have hmass : (sourceLaw d σ).real S ≤ Real.exp (-((b - s) * R) ^ 2 / 2) := by
    apply le_trans _ (projection_chernoff hσ₀ he (mul_nonneg hc.le hR.le))
    apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx
    change (b - s) * R ≤ ⟪e, x⟫ / σ
    rw [← hnorm]
    exact div_le_div_of_nonneg_right (hS x hx) hσ₀.le
  rcases (measureReal_nonneg (μ := sourceLaw d σ) (s := S)).eq_or_lt with hzero | hpos
  · rw [← hzero, zero_div, Real.log_zero]
    positivity
  have hlogmass := Real.log_le_log hpos hmass
  have hlogP := Real.log_le_log (Real.exp_pos _) hP
  rw [Real.log_exp] at hlogmass hlogP
  rw [Real.log_div hpos.ne' hP₀.ne']
  calc
    _ ≤ -((b - s) * R) ^ 2 / 2 - (-D * R ^ 2) := sub_le_sub hlogmass hlogP
    _ = (D - (b - s) ^ 2 / 2) * R ^ 2 := by ring
    _ ≤ δ * R ^ 2 := mul_le_mul_of_nonneg_right hexponent (sq_nonneg R)

end Journal.BinTail