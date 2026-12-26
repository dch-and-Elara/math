import QuantumScalar.Projection
import Annulus.Reference

namespace Journal.QuantumWindows

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Gaussian.Achieve
open Journal.QuantumScalar Journal.Window Journal.Annulus
open Filter Set MeasureTheory
open scoped Topology

noncomputable section

variable {d : ℕ}

theorem modeWindow_measurable (σ e t : ℝ) (v : Signal d) :
    MeasurableSet (modeWindow σ e t v) :=
  crossoverWindow_measurable _ _ _ _

/-- With e = k/4, the whole observation window lies within kR of cRv.
The event is uniform in direction. -/
theorem eventually_modeWindow_close (d : ℕ) (σ : ℝ) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ t in cheapLimit, ∀ (v : Signal d), ‖v‖ = 1 →
      ∀ y ∈ modeWindow σ (k / 4) t v,
        ‖y - (crossoverSlope σ * observationScale t) • v‖ ≤ k * observationScale t := by
  let c := crossoverSlope σ
  have hY := (((observationLevel_ratio_limit σ).comp observationScale_tendsto).sub
    (tendsto_const_nhds (x := c))).abs
  rw [sub_self, abs_zero] at hY
  have hsmall : 0 < k / 4 := by linarith
  filter_upwards [hY.eventually (Iio_mem_nhds hsmall),
    (log_div_tendsto.comp observationScale_tendsto).eventually (Iio_mem_nhds hsmall),
    observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with t hY hlog hR
  intro v hv y hy
  let R := observationScale t
  have hY' : |observationLevel σ R / R - c| < k / 4 := hY
  have hlog' : Real.log R / R < k / 4 := hlog
  have hloc : |observationLevel σ R - c * R| ≤ (k / 4) * R := by
    rw [show observationLevel σ R - c * R = (observationLevel σ R / R - c) * R by
      rw [sub_mul, div_mul_cancel₀ _ hR.ne'], abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_right hY'.le hR.le
  have hlogR := ((div_lt_iff₀ hR).1 hlog').le
  change y ∈ crossoverWindow v (observationLevel σ R) (k / 4 * R) (Real.log R) at hy
  have h := crossoverWindow_distance hv hy (c * R)
  change ‖y - (c * R) • v‖ ≤ k * R
  linarith only [h, hloc, hlogR, mul_nonneg hk.le hR.le]

theorem radialAnnulus_of_close {σ R k : ℝ} (hc : 0 ≤ crossoverSlope σ) (hR : 0 ≤ R)
    {v y : Signal d} (hv : ‖v‖ = 1)
    (hy : ‖y - (crossoverSlope σ * R) • v‖ ≤ k * R) :
    y ∈ radialAnnulus d R (crossoverSlope σ - k) (crossoverSlope σ + k) := by
  let c := crossoverSlope σ
  let z : Signal d := (c * R) • v
  have hz : ‖z‖ = c * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hR), hv, mul_one]
  have hlo := norm_le_norm_sub_add z y
  rw [norm_sub_rev z y, hz] at hlo
  have hhi := norm_le_norm_sub_add y z
  rw [hz] at hhi
  change (c - k) * R ≤ ‖y‖ ∧ ‖y‖ ≤ (c + k) * R
  change ‖y - z‖ ≤ k * R at hy
  constructor <;> linarith only [hy, hlo, hhi]

theorem radialAnnulus_mono_width (d : ℕ) (R c : ℝ) {k b : ℝ} (hR : 0 ≤ R) (hk : k ≤ b) :
    radialAnnulus d R (c - k) (c + k) ⊆ radialAnnulus d R (c - b) (c + b) := by
  intro y hy
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hk c) hR).trans hy.1,
    hy.2.trans (mul_le_mul_of_nonneg_right (add_le_add_right hk c) hR)⟩

private theorem modeCenter_close {σ R ε H : ℝ} (hR : 0 < R) {v : Signal d}
    (hv : ‖v‖ = 1) (hH : |H / R - signalRadius σ| ≤ 3 * ε) :
    ‖H • v - (signalRadius σ * R) • v‖ ≤ (3 * ε) * R := by
  rw [← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs,
    show H - signalRadius σ * R = (H / R - signalRadius σ) * R by field_simp [hR.ne'],
    abs_mul, abs_of_pos hR]
  exact mul_le_mul_of_nonneg_right hH hR.le

/-- Uniform lower and upper radii for the translated noise on the real window. -/
theorem shifted_radius_of_close {σ R k ε H : ℝ} (hR : 0 < R) (hε : 3 * ε ≤ k)
    {v y : Signal d} (hv : ‖v‖ = 1) (hH : |H / R - signalRadius σ| ≤ 3 * ε)
    (hy : ‖y - (crossoverSlope σ * R) • v‖ ≤ k * R) :
    (1 - 2 * k) * R ≤ ‖y - H • v‖ ∧ ‖y - H • v‖ ≤ (1 + 2 * k) * R := by
  let a := (signalRadius σ * R) • v
  let c := (crossoverSlope σ * R) • v
  let z := H • v
  have hbase : ‖a - c‖ = R := by
    dsimp only [a, c]
    rw [← sub_smul, show signalRadius σ * R - crossoverSlope σ * R = R by
      unfold crossoverSlope; ring, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hv, mul_one]
  have hcentre : ‖z - a‖ ≤ k * R :=
    (modeCenter_close hR hv hH).trans (mul_le_mul_of_nonneg_right hε hR.le)
  have htri₁ := dist_triangle y c z
  have htri₂ := dist_triangle c a z
  have htri₃ := dist_triangle a z c
  have htri₄ := dist_triangle z y c
  rw [dist_comm c a, dist_comm a z, dist_comm c z] at htri₂
  rw [dist_comm a z] at htri₃
  rw [dist_comm z y] at htri₄
  simp only [dist_eq_norm] at htri₁ htri₂ htri₃ htri₄
  change ‖y - c‖ ≤ k * R at hy
  change (1 - 2 * k) * R ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ (1 + 2 * k) * R
  constructor <;> linarith only [htri₁, htri₂, htri₃, htri₄, hbase, hcentre, hy,
    norm_sub_rev c z]

/-- A gap between the physical mode centres makes their actual windows
disjoint, once the shared tube width and height errors are small enough. -/
theorem modeWindows_disjoint_of_close {σ t k e ε g H₁ H₂ : ℝ}
    (hσ : 1 / 2 < σ) (hR : 0 < observationScale t) (hε : 3 * ε ≤ k) (hkg : 6 * k < g)
    {v₁ v₂ : Signal d} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hH₁ : |H₁ / observationScale t - signalRadius σ| ≤ 3 * ε)
    (hH₂ : |H₂ / observationScale t - signalRadius σ| ≤ 3 * ε)
    (hgap : g * observationScale t ≤ dist (H₁ • v₁) (H₂ • v₂))
    (hclose : ∀ v : Signal d, ‖v‖ = 1 → ∀ y ∈ modeWindow σ e t v,
      ‖y - (crossoverSlope σ * observationScale t) • v‖ ≤ k * observationScale t) :
    Disjoint (modeWindow σ e t v₁) (modeWindow σ e t v₂) := by
  let R := observationScale t
  let a := signalRadius σ
  let c := crossoverSlope σ
  have hc : 1 < c := by dsimp [c, crossoverSlope]; linarith [signalRadius_gt_two hσ]
  have ha : 0 < a := by dsimp [a]; linarith [signalRadius_gt_two hσ]
  have hac : a ≤ 2 * c := by dsimp [a, c, crossoverSlope] at *; linarith
  refine Set.disjoint_left.2 fun y hy₁ hy₂ => ?_
  let z₁ := (c * R) • v₁
  let z₂ := (c * R) • v₂
  let x₁ := (a * R) • v₁
  let x₂ := (a * R) • v₂
  have ht₁ : dist y z₁ ≤ k * R := by rw [dist_eq_norm]; exact hclose v₁ hv₁ y hy₁
  have ht₂ : dist y z₂ ≤ k * R := by rw [dist_eq_norm]; exact hclose v₂ hv₂ y hy₂
  have hz : dist z₁ z₂ ≤ 2 * k * R := by
    linarith only [dist_triangle_left z₁ z₂ y, ht₁, ht₂]
  have hscale : dist x₁ x₂ ≤ 2 * dist z₁ z₂ := by
    dsimp only [x₁, x₂, z₁, z₂]
    rw [dist_smul₀, dist_smul₀, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos ha hR), abs_of_pos (mul_pos (zero_lt_one.trans hc) hR), ← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_right hac hR.le]) dist_nonneg
  have h₁ : dist (H₁ • v₁) x₁ ≤ k * R := by
    rw [dist_eq_norm]
    exact (modeCenter_close hR hv₁ hH₁).trans (mul_le_mul_of_nonneg_right hε hR.le)
  have h₂ : dist (H₂ • v₂) x₂ ≤ k * R := by
    rw [dist_eq_norm]
    exact (modeCenter_close hR hv₂ hH₂).trans (mul_le_mul_of_nonneg_right hε hR.le)
  have htri₁ := dist_triangle (H₁ • v₁) x₁ (H₂ • v₂)
  have htri₂ := dist_triangle_right x₁ (H₂ • v₂) x₂
  linarith only [h₁, h₂, hscale, hz, hgap, htri₁, htri₂, mul_lt_mul_of_pos_right hkg hR]

#print axioms eventually_modeWindow_close
#print axioms radialAnnulus_of_close
#print axioms shifted_radius_of_close
#print axioms modeWindows_disjoint_of_close

end
end Journal.QuantumWindows
