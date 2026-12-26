import QuantumTest.Static
import Gaussian.PhysicalMass
import Localization.Asymptotic

namespace Journal.QuantumTest

open Gaussian Gaussian.Threshold Comparison Coarse Journal.Localization MeasureTheory Filter Metric Set
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

private theorem exists_tracking_le_of_budget (σ a h : ℝ) (p : NonSignalingPolicy d)
    {A : Set (SenderMark d)} (hA : MeasurableSet A) (hD : A ⊆ Localization.discarded a h)
    (y₀ : Signal d) {L k : ℝ} (hnoise : ∀ m ∈ A, ∀ y ∈ ball y₀ 1, ‖y - m.2‖ ≤ L)
    (hbudget : Localization.discardedTracking σ a h p <
      gaussianFloor d L * (ENNReal.ofReal k * volume (ball y₀ 1))) :
    ∃ y ∈ ball y₀ 1, staticTrackingOn σ p A y ≤ ENNReal.ofReal k := by
  by_contra! hn
  have hav : ENNReal.ofReal k * volume (ball y₀ 1) ≤ ∫⁻ y in ball y₀ 1, staticTrackingOn σ p A y := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_ball fun y hy => (hn y hy).le
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hav zero_le).trans
    (static_tracking_mul_floor_le σ a h p hA measurableSet_ball hD hnoise))) hbudget

private theorem gaussianFloor_at_scale {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) (ρ : ℝ) :
    gaussianFloor d (ρ * observationScale t) =
      ENNReal.ofReal (t ^ (ρ ^ 2) / Real.sqrt (2 * Real.pi) ^ d) := by
  have hR := (Localization.observationScale_parameters ht ht₁).2
  unfold gaussianFloor
  rw [Real.rpow_def_of_pos ht, show -((ρ * observationScale t) ^ 2) / 2 =
    Real.log t * ρ ^ 2 by rw [mul_pow, hR]; ring]

/-- In a common unit observation ball, the static tracking charge is
power-small on the first-gain mass scale. The conclusion is uniform in the
center, the sender-mark event, and the near-gain policy. -/
theorem eventually_exists_staticTrackingOn_le_large_variance (d : ℕ) {σ γ r : ℝ}
    (hσ : 1 / 2 < σ) (hγ : 0 < γ) (hr : 0 < r) (hr₁ : r < 1) :
    ∃ β > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      ∀ y₀ : Signal d, ∀ A : Set (SenderMark d), MeasurableSet A →
        A ⊆ Localization.discarded (affineSlope σ t) (observationScale t / 4) →
        (∀ m ∈ A, dist m.2 y₀ ≤ r * observationScale t) →
        ∃ y ∈ ball y₀ 1, staticTrackingOn σ p A y ≤ ENNReal.ofReal (rareMassScale σ t * t ^ β) := by
  let ρ := (r + 1) / 2
  have hρ₀ : 0 < ρ := by dsimp [ρ]; linarith
  have hρ₁ : ρ < 1 := by dsimp [ρ]; linarith
  have hrρ : 0 < ρ - r := by dsimp [ρ]; linarith
  let β := (1 - ρ ^ 2) / 2
  have hβ : 0 < β := by dsimp [β]; nlinarith
  obtain ⟨K, hK, hbudget⟩ := near_bounds d σ γ hγ
  let N := Real.sqrt (2 * Real.pi) ^ d
  let V := (volume : Measure (Signal d)).real (ball 0 1)
  have hN : 0 < N := by dsimp [N]; positivity
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_ne_top
  let δ := V / (2 * N * K)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpos : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht₁ => ⟨ht, ht₁⟩⟩
  refine ⟨β, hβ, ?_⟩
  filter_upwards [hpos, observationScale_tendsto.eventually
      (eventually_ge_atTop (1 / (ρ - r))), Journal.RateBridge.rareMassScale_eventually_pos σ,
      hbudget, near_power_error d hσ hγ hβ 2 hδ]
    with t ht hR hP hcoarse hpower
  intro p hp y₀ A hA hD hnear
  let R := observationScale t
  let P := rareMassScale σ t
  let a := affineSlope σ t
  let h := R / 4
  let q := discardedProbability σ t p
  have hR' : r * R + 1 ≤ ρ * R := by
    have hm := (div_le_iff₀ hrρ).mp hR
    change 1 ≤ R * (ρ - r) at hm
    linarith only [hm]
  have hnoise (m : SenderMark d) (hm : m ∈ A) (y : Signal d) (hy : y ∈ ball y₀ 1) :
      ‖y - m.2‖ ≤ ρ * R := by
    rw [← dist_eq_norm]
    have hy' : dist y y₀ < 1 := hy
    have hm' : dist y₀ m.2 ≤ r * R := by rw [dist_comm]; exact hnear m hm
    linarith only [dist_triangle y y₀ m.2, hy', hm', hR']
  refine exists_tracking_le_of_budget σ a h p hA hD y₀ hnoise ?_
  have hcost : Localization.discardedTracking σ a h p ≤ ENNReal.ofReal (K * q * t * R ^ 2) := by
    rw [discardedTracking_eq σ a h p hp.moments]
    apply ENNReal.ofReal_le_ofReal
    have hk : 0 ≤ keptTrackingSquare σ a (Posterior.gain (a * σ)) h p :=
      integral_nonneg fun _ => sq_nonneg _
    exact (le_add_of_nonneg_left hk).trans (hcoarse p hp).tracking
  have hpow : q * t ^ β * R ^ 2 ≤ δ * P := hpower p hp
  have he₁ : t ^ β * t ^ (1 - β) = t := by
    rw [← Real.rpow_add ht.1, show β + (1 - β) = 1 by ring, Real.rpow_one]
  have he₂ : t ^ (1 - β) = t ^ (ρ ^ 2) * t ^ β := by
    rw [← Real.rpow_add ht.1]
    congr 1
    dsimp [β]
    ring
  have hsmall : K * q * t * R ^ 2 ≤ V / (2 * N) * (P * t ^ (ρ ^ 2) * t ^ β) := by
    calc
      _ = K * (q * t ^ β * R ^ 2) * t ^ (1 - β) := by
        calc
          _ = K * q * (t ^ β * t ^ (1 - β)) * R ^ 2 := by rw [he₁]
          _ = _ := by ring
      _ ≤ K * (δ * P) * t ^ (1 - β) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK.le)
          (Real.rpow_nonneg ht.1.le _)
      _ = _ := by
        rw [he₂]
        dsimp [δ]
        field_simp [hN.ne', hK.ne']
  have hstrict : K * q * t * R ^ 2 < V / N * (P * t ^ (ρ ^ 2) * t ^ β) := by
    apply hsmall.trans_lt
    exact mul_lt_mul_of_pos_right (by
      rw [show V / (2 * N) = (V / N) / 2 by ring]
      linarith [div_pos hV hN]) (mul_pos (mul_pos hP (Real.rpow_pos_of_pos ht.1 _))
        (Real.rpow_pos_of_pos ht.1 _))
  apply hcost.trans_lt
  rw [gaussianFloor_at_scale ht.1 ht.2, Measure.addHaar_ball_center volume y₀ 1,
    ← ENNReal.ofReal_toReal (measure_ball_ne_top (μ := (volume : Measure (Signal d))) (x := 0) (r := 1)),
    ← ENNReal.ofReal_mul (mul_nonneg hP.le (Real.rpow_nonneg ht.1.le _)),
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ht.1.le _) hN.le)]
  have htarget : 0 < t ^ (ρ ^ 2) / N * (P * t ^ β * V) :=
    mul_pos (div_pos (Real.rpow_pos_of_pos ht.1 _) hN)
      (mul_pos (mul_pos hP (Real.rpow_pos_of_pos ht.1 _)) hV)
  apply (ENNReal.ofReal_lt_ofReal_iff htarget).mpr
  exact hstrict.trans_eq (by ring)

end

end Journal.QuantumTest
