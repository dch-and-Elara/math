import Gaussian.PhysicalMass
import RateBridge.Asymptotics
import SignalGrid.Grid
import LiftReadout.Rare
import Window.Geometry

namespace Journal.CostErrors

open Gaussian Gaussian.Threshold Coarse Filter RateBridge
open scoped Topology

noncomputable section

private theorem eventually_log_factor_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (K : ℝ) :
    ∀ᶠ t in cheapLimit, K * (t ^ a * observationScale t ^ 2) ≤ δ := by
  have h := (rpow_mul_observationScale_pow_tendsto ha 2).const_mul K
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hδ)

private theorem disturbance_sum_le {N P B g : ℝ} (hN : 0 ≤ N) (hNg : N * g ≤ 1)
    (hP : 0 ≤ P) (hg : 0 < g) (hg₁ : g ≤ 1) :
    N * LiftReadout.disturbance P B g ≤ 8 * B ^ 2 * P * g ^ 8 := by
  have hInv : 1 ≤ g⁻¹ := (one_le_inv₀ hg).2 hg₁
  calc
    _ ≤ N * ((2 * g⁻¹) * ((2 * B) ^ 2 * (P * g ^ 10))) := by
      unfold LiftReadout.disturbance
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith only [hInv]) (by positivity)) hN
    _ = (N * g) * (8 * B ^ 2 * P * g ^ 8) := by
      field_simp [hg.ne']
      ring
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hNg
        (show 0 ≤ 8 * B ^ 2 * P * g ^ 8 by positivity)

/-- The three physical comparison errors on the common tariff and rare-mass
scale. The bound on the disturbance is uniform over the number of cells. -/
theorem eventually_cost_errors (d : ℕ) {σ γ ζ δ : ℝ}
    (hσ : 1 / 2 < σ) (hγ : 0 < γ) (hζ : 0 < ζ) (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit,
      let R := observationScale t
      let κ := 10 * ((d : ℝ) + 1) * ζ
      let g := t ^ κ
      let ξ := ζ / 2
      let P := rareMassScale σ t
      let B := (signalRadius σ + 2) * R
      let b := SignalGrid.gridConstant d * t ^ ζ
      ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
        (d : ℝ) * (B ^ 2 * (3 * g)) * (t * P * t ^ (-ξ)) ≤ δ * (t * P) ∧
        4 * B * b * discardedProbability σ t p * t ^ (1 - ξ) ≤ δ * (t * P) ∧
        ∀ N : ℝ, 0 ≤ N → N * g ≤ 1 →
          N * (t ^ (1 - ξ) * LiftReadout.disturbance P B g) ≤ δ * (t * P) := by
  let κ := 10 * ((d : ℝ) + 1) * ζ
  let ξ := ζ / 2
  let A := signalRadius σ + 2
  let C := 4 * A * SignalGrid.gridConstant d
  have hξ : 0 < ξ := half_pos hζ
  have hA : 0 < A := by dsimp [A]; linarith [signalRadius_gt_two hσ]
  have hgrid : 0 < SignalGrid.gridConstant d :=
    (pow_pos (by norm_num : (0 : ℝ) < 3) d).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hC : 0 < C := by dsimp [C]; positivity
  have hκ : 10 * ζ ≤ κ := by
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    dsimp [κ]
    nlinarith only [mul_nonneg hd hζ.le]
  have hκ₀ : 0 ≤ κ := (mul_nonneg (by norm_num) hζ.le).trans hκ
  have h₁ : 0 < κ - ξ := by dsimp [ξ]; linarith only [hζ, hκ]
  have h₃ : 0 < 8 * κ - ξ := by dsimp [ξ]; linarith only [hζ, hκ]
  have ht01 : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht₁ => ⟨ht, ht₁⟩⟩
  filter_upwards [ht01, rareMassScale_eventually_pos σ,
    eventually_log_factor_le h₁ hδ ((d : ℝ) * (A ^ 2 * 3)),
    near_power_error d hσ hγ hξ 1 (div_pos hδ hC),
    eventually_log_factor_le h₃ hδ (8 * A ^ 2)] with t ht hP hsmall₁ hsmall₂ hsmall₃
  dsimp only
  intro p hp
  let R := observationScale t
  let P := rareMassScale σ t
  let g := t ^ κ
  let B := A * R
  let b := SignalGrid.gridConstant d * t ^ ζ
  let q := discardedProbability σ t p
  have htp : 0 ≤ t * P := mul_nonneg ht.1.le hP.le
  refine ⟨?_, ?_, ?_⟩
  · change (d : ℝ) * (B ^ 2 * (3 * g)) * (t * P * t ^ (-ξ)) ≤ δ * (t * P)
    have he : g * t ^ (-ξ) = t ^ (κ - ξ) := by
      rw [show g = t ^ κ from rfl, ← Real.rpow_add ht.1, sub_eq_add_neg]
    calc
      _ = ((d : ℝ) * (A ^ 2 * 3) * ((g * t ^ (-ξ)) * R ^ 2)) * (t * P) := by
        dsimp [B]; ring
      _ ≤ _ := by rw [he]; exact mul_le_mul_of_nonneg_right hsmall₁ htp
  · change 4 * B * b * q * t ^ (1 - ξ) ≤ δ * (t * P)
    have he : t ^ ζ * t ^ (1 - ξ) = t * t ^ ξ := by
      rw [← Real.rpow_add ht.1, show ζ + (1 - ξ) = 1 + ξ by dsimp [ξ]; ring,
        Real.rpow_add ht.1, Real.rpow_one]
    have hmass : q * t ^ ξ * R ≤ δ / C * P := by simpa only [pow_one] using hsmall₂ p hp
    calc
      _ = (C * q * R) * (t ^ ζ * t ^ (1 - ξ)) := by dsimp [C, B, b]; ring
      _ = (C * t) * (q * t ^ ξ * R) := by rw [he]; ring
      _ ≤ (C * t) * (δ / C * P) := mul_le_mul_of_nonneg_left hmass (mul_nonneg hC.le ht.1.le)
      _ = _ := by field_simp [hC.ne']
  · intro N hN hNg
    change N * g ≤ 1 at hNg
    change N * (t ^ (1 - ξ) * LiftReadout.disturbance P B g) ≤ δ * (t * P)
    have hg : 0 < g := Real.rpow_pos_of_pos ht.1 κ
    have hg₁ : g ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le hκ₀
    have hg8 : g ^ 8 = t ^ (8 * κ) := by
      calc
        g ^ 8 = g ^ (8 : ℝ) := (Real.rpow_natCast g 8).symm
        _ = t ^ (κ * 8) := (Real.rpow_mul ht.1.le κ 8).symm
        _ = _ := by rw [mul_comm κ 8]
    have he : t ^ (1 - ξ) * g ^ 8 = t ^ (8 * κ - ξ) * t := by
      rw [hg8, ← Real.rpow_add ht.1, show (1 - ξ) + 8 * κ = (8 * κ - ξ) + 1 by ring,
        Real.rpow_add ht.1, Real.rpow_one]
    calc
      _ = t ^ (1 - ξ) * (N * LiftReadout.disturbance P B g) := by ring
      _ ≤ t ^ (1 - ξ) * (8 * B ^ 2 * P * g ^ 8) :=
        mul_le_mul_of_nonneg_left (disturbance_sum_le hN hNg hP.le hg hg₁) (Real.rpow_nonneg ht.1.le _)
      _ = (8 * A ^ 2 * (t ^ (8 * κ - ξ) * R ^ 2)) * (t * P) := by
        calc
          _ = (8 * B ^ 2 * P) * (t ^ (1 - ξ) * g ^ 8) := by ring
          _ = _ := by rw [he]; dsimp [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall₃ htp

/-- The likelihood comparison uses the actual dimension-dependent fine-bin diameter. -/
theorem likelihoodFactor_tendsto (d : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (fun t => Window.likelihoodFactor (2 * observationScale t) (SignalGrid.gridConstant d * t ^ ζ))
      cheapLimit (𝓝 1) := by
  let K := SignalGrid.gridConstant d
  have hb : Tendsto (fun t => K * t ^ ζ) cheapLimit (𝓝 0) := by
    simpa only [pow_zero, mul_one, mul_zero] using
      (rpow_mul_observationScale_pow_tendsto hζ 0).const_mul K
  have hRb : Tendsto (fun t => (2 * observationScale t) * (K * t ^ ζ)) cheapLimit (𝓝 0) := by
    have h := (rpow_mul_observationScale_pow_tendsto hζ 1).const_mul (2 * K)
    rw [mul_zero] at h
    apply h.congr (fun t => ?_)
    rw [pow_one]
    ring
  have h := Real.continuous_exp.continuousAt.tendsto.comp (hRb.add ((hb.pow 2).div_const 2)).neg
  simpa [Function.comp_def, Window.likelihoodFactor, K] using h

#print axioms eventually_cost_errors
#print axioms likelihoodFactor_tendsto

end
end Journal.CostErrors
