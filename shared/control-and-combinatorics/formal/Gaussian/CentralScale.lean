import Gaussian.PhysicalMass
import Window.Geometry

namespace Journal.Gaussian
open Filter MeasureTheory Set Comparison Coarse Posterior Threshold
open scoped Topology ENNReal
variable {d : ℕ}
set_option maxHeartbeats 800000

theorem central_radii {σ : ℝ} (hs : 1/2 < σ) :
    ∃ ρ > (0 : ℝ), 1 < crossoverSlope σ - ρ ∧
    ∃ ξ > (1 : ℝ), rareSlope σ ^ 2 < ξ+3 ∧ ξ < (crossoverSlope σ - ρ)^2 := by
  have hc : 1 < crossoverSlope σ := by unfold crossoverSlope; linarith [signalRadius_gt_two hs]
  obtain ⟨ξ,hξ,hξ'⟩ := exists_between (show max 1 (rareSlope σ ^ 2 - 3) < (crossoverSlope σ)^2 by
    rw [crossover_identity hs]
    exact max_lt (by nlinarith [sq_pos_of_pos (rareSlope_pos hs)]) (by linarith))
  have hroot := Real.sqrt_lt (show 0 ≤ ξ by linarith [(max_lt_iff.mp hξ).1]) (by linarith : 0 ≤ crossoverSlope σ)
  obtain ⟨L,hL,hL'⟩ := exists_between (max_lt hc (hroot.mpr hξ'))
  refine ⟨crossoverSlope σ-L,by linarith,by linarith [(max_lt_iff.mp hL).1],
    ξ,(max_lt_iff.mp hξ).1,by linarith [(max_lt_iff.mp hξ).2],?_⟩
  rw [sub_sub_cancel]
  exact (Real.sqrt_lt (by linarith [(max_lt_iff.mp hξ).1]) (by linarith [(max_lt_iff.mp hL).1])).mp
    (max_lt_iff.mp hL).2

theorem central_power_error (d : ℕ) {σ γ ξ δ : ℝ} (hs : 1/2 < σ) (hγ : 0 < γ)
    (hξ : 1 < ξ) (hgap : rareSlope σ ^ 2 < ξ+3) (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      let q := discardedProbability σ t p
      let R := observationScale t
      t^ξ*(q*R^8) ≤ δ*(t*rareMassScale σ t) ∧
      t^ξ*(q*R^2) ≤ δ*(t*rareMassScale σ t) ∧
      t^ξ*(t^4*R^2) ≤ δ*(t*rareMassScale σ t) := by
  let e := (ξ+3-rareSlope σ ^ 2)/2
  have he : 0 < e := half_pos (sub_pos.mpr hgap)
  have hv := sub_pos.mpr hξ
  have ht : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ hp _ => hp⟩
  filter_upwards [ht,near_power_error d hs hγ hv 8 hδ,near_power_error d hs hγ hv 2 hδ,
    near_power_error d hs hγ he 2 hδ,near_power_lower d σ γ hγ he]
    with t ht h1 h2 h3 h4
  intro p hp q R
  dsimp only [q,R]
  have hu : t ^ (ξ-1)*t = t^ξ := by rw [Real.rpow_sub_one ht.ne',div_mul_cancel₀ _ ht.ne']
  have hx : t^ξ*t^4 = t^(rareSlope σ ^ 2+e)*t^e*t := by
    rw [← Real.rpow_add ht,show rareSlope σ ^ 2 + e + e = ξ + 3 by unfold e; ring,
      Real.rpow_add ht,show t^(3:ℝ) = t^3 by norm_cast] <;> ring
  refine ⟨?_,?_,?_⟩
  · rw [← hu]
    linarith only [mul_le_mul_of_nonneg_right (h1 p hp) ht.le]
  · rw [← hu]
    linarith only [mul_le_mul_of_nonneg_right (h2 p hp) ht.le]
  · rw [← mul_assoc,hx]
    have hy := mul_le_mul_of_nonneg_right (h4 p hp)
      (show 0 ≤ t^e*t*R^2 by positivity)
    unfold R at hy
    linarith only [hy,mul_le_mul_of_nonneg_right (h3 p hp) ht.le]

theorem gain_fourth_bound (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    gain (affineSlope σ t * σ)^2 ≤ (2*(1+4*σ^2))^4 * σ^4 * t^4 := by
  let a := affineSlope σ t
  let C := 2*(1+4*σ^2)
  have ha := affineSlope_linear_bound σ ht
  have he : gain (a*σ) ≤ (a*σ)^2 :=
    div_le_self (sq_nonneg _) (by unfold variance; linarith [sq_nonneg (a*σ)])
  calc
    _ ≤ ((a*σ)^2)^2 := pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (variance_pos _).le) he _
    _ = a^4 * σ^4 := by ring
    _ ≤ (C*t)^4 * σ^4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.1 ha.2 _) (by positivity)
    _ = _ := by unfold C; ring

#print axioms central_power_error
end Journal.Gaussian
