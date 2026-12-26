import Gaussian.RareRate

namespace Journal.RateBridge

open Gaussian Gaussian.Threshold Filter Set
open scoped Topology

private theorem cheap_eventually : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
  eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht1 => ⟨ht, ht1⟩⟩

private theorem observationScale_eventually_pos : ∀ᶠ t in cheapLimit, 0 < observationScale t :=
  observationScale_tendsto.eventually (eventually_gt_atTop 0)

/-- The rare mass is strictly positive along the small-t filter. -/
theorem rareMassScale_eventually_pos (σ : ℝ) : ∀ᶠ t in cheapLimit, 0 < rareMassScale σ t := by
  filter_upwards [observationScale_eventually_pos] with t hR
  exact sourceMass_pos σ hR

private theorem log_tariff_eq {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Real.log t = -(observationScale t)^2 / 2 := by
  calc
    _ = Real.log (tariff (observationScale t)) :=
      congrArg Real.log (tariff_observationScale ht ht1).symm
    _ = _ := Real.log_exp _

/-- The observation scale grows more slowly than every negative power of t,
including after raising the scale to an arbitrary natural power. -/
theorem rpow_mul_observationScale_pow_tendsto {η : ℝ} (hη : 0 < η) (N : ℕ) :
    Tendsto (fun t => t ^ η * observationScale t ^ N) cheapLimit (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((N : ℝ) / 2) (η/2)
    (half_pos hη)).comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  apply (h.comp observationScale_tendsto).congr'
  filter_upwards [cheap_eventually, observationScale_eventually_pos] with t ht hR
  let R := observationScale t
  change (R^2) ^ ((N : ℝ)/2) * Real.exp (-(η/2) * R^2) = t^η * R^N
  have hpow : (R^2) ^ ((N : ℝ)/2) = R^N := by
    rw [← Real.rpow_natCast_mul hR.le 2,
      show ((2 : ℕ) : ℝ) * ((N : ℝ) / 2) = (N : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hpow, Real.rpow_def_of_pos ht.1, log_tariff_eq ht.1 ht.2.le]
  change R^N * Real.exp (-(η/2) * R^2) = Real.exp (-(R^2) / 2 * η) * R^N
  rw [show -(R^2) / 2 * η = -(η/2) * R^2 by ring, mul_comm]

theorem eventually_rpow_mul_observationScale_sq_le_one {η : ℝ} (hη : 0 < η) (C : ℝ) :
    ∀ᶠ t in cheapLimit, t^η * C * observationScale t ^ 2 ≤ 1 := by
  have h := (rpow_mul_observationScale_pow_tendsto hη 2).mul_const C
  rw [zero_mul] at h
  filter_upwards [h.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with t ht
  have h' : (t ^ η * observationScale t ^ 2) * C < 1 := ht
  simpa only [mul_right_comm] using h'.le

/-- A fixed logarithmic factor can be absorbed by any positive power of t. -/
theorem rpow_mul_rareMassScale_mul_sq_eventually_le (σ C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in cheapLimit, t ^ η * rareMassScale σ t * C * observationScale t ^ 2 ≤
      rareMassScale σ t := by
  filter_upwards [rareMassScale_eventually_pos σ, eventually_rpow_mul_observationScale_sq_le_one hη C]
    with t hP ht
  calc
    _ = (t ^ η * C * observationScale t ^ 2) * rareMassScale σ t := by ring
    _ ≤ _ := mul_le_of_le_one_left hP.le ht

/-- Once the logarithmic factor is absorbed, the implication holds uniformly
over the possible values of q. Its nonnegativity follows from the premise. -/
theorem eventually_rpow_mul_rareMassScale_le_of_le_mul_sq_of_sign (σ C : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ t in cheapLimit, ∀ q : ℝ, (0 ≤ C ∨ 0 ≤ q) →
      rareMassScale σ t ≤ C * q * observationScale t ^ 2 →
      t ^ η * rareMassScale σ t ≤ q := by
  filter_upwards [cheap_eventually, rareMassScale_eventually_pos σ,
    eventually_rpow_mul_observationScale_sq_le_one hη C] with t ht hP hfactor
  intro q hsign hPq
  have hq : 0 ≤ q := by
    rcases hsign with hC | hq
    · by_contra! hq
      exact (not_lt_of_ge (hPq.trans
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC hq.le)
          (sq_nonneg _)))) hP
    · exact hq
  calc
    _ ≤ t ^ η * (C * q * observationScale t ^ 2) :=
      mul_le_mul_of_nonneg_left hPq (Real.rpow_nonneg ht.1.le _)
    _ = q * (t ^ η * C * observationScale t ^ 2) := by ring
    _ ≤ q := mul_le_of_le_one_right hq hfactor

theorem eventually_rpow_mul_rareMassScale_le_of_le_mul_sq (σ : ℝ) {η C : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) :
    ∀ᶠ t in cheapLimit, ∀ q : ℝ, rareMassScale σ t ≤ C * q * observationScale t ^ 2 →
      t ^ η * rareMassScale σ t ≤ q :=
  (eventually_rpow_mul_rareMassScale_le_of_le_mul_sq_of_sign σ C hη).mono
    fun _ h q hq => h q (Or.inl hC) hq

theorem rpow_mul_rareMassScale_le_of_eventually_le_mul_sq (σ : ℝ) (q : ℝ → ℝ) {η C : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C)
    (hq : ∀ᶠ t in cheapLimit, rareMassScale σ t ≤ C * q t * observationScale t ^ 2) :
    ∀ᶠ t in cheapLimit, t ^ η * rareMassScale σ t ≤ q t := by
  filter_upwards [eventually_rpow_mul_rareMassScale_le_of_le_mul_sq σ hη hC, hq] with t h ht
  exact h (q t) ht

/-- The logarithmic rate of the actual rare-mass scale as a function of the tariff. -/
theorem rareMassScale_log_rate (σ : ℝ) :
    Tendsto (fun t => Real.log (rareMassScale σ t) / Real.log t)
      cheapLimit (𝓝 (rareSlope σ ^ 2)) := by
  have h := ((sourceMass_rate σ).comp observationScale_tendsto).const_mul (-2)
  rw [show (-2 : ℝ) * (-(rareSlope σ)^2 / 2) = rareSlope σ ^ 2 by ring] at h
  apply h.congr'
  filter_upwards [cheap_eventually, observationScale_eventually_pos] with t ht hR
  change (-2 : ℝ) * (Real.log (sourceMass σ (observationScale t)) / (observationScale t)^2) =
    Real.log (rareMassScale σ t) / Real.log t
  rw [sourceMass_eq, log_tariff_eq ht.1 ht.2.le]
  field_simp [hR.ne']

/-- The actual rare mass lies between the two powers with exponents on
either side of its logarithmic rate. -/
theorem rareMassScale_eventually_rpow_bounds (σ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in cheapLimit,
      t ^ (rareSlope σ ^ 2 + η) ≤ rareMassScale σ t ∧
        rareMassScale σ t ≤ t ^ (rareSlope σ ^ 2 - η) := by
  have h := rareMassScale_log_rate σ
  have hlow := h.eventually (Ioi_mem_nhds (sub_lt_self (rareSlope σ ^ 2) hη))
  have hupp := h.eventually (Iio_mem_nhds (lt_add_of_pos_right (rareSlope σ ^ 2) hη))
  filter_upwards [cheap_eventually, rareMassScale_eventually_pos σ, hlow, hupp] with t ht hP hlo hhi
  have hneg := Real.log_neg ht.1 ht.2
  have hlo' : (rareSlope σ ^ 2 - η) < Real.log (rareMassScale σ t) / Real.log t := hlo
  have hhi' : Real.log (rareMassScale σ t) / Real.log t < (rareSlope σ ^ 2 + η) := hhi
  have h₁ := (div_le_iff_of_neg hneg).mp hhi'.le
  have h₂ := (le_div_iff_of_neg hneg).mp hlo'.le
  constructor
  · rw [Real.rpow_def_of_pos ht.1, ← Real.exp_log hP, Real.exp_le_exp]
    simpa only [mul_comm] using h₁
  · rw [Real.rpow_def_of_pos ht.1, ← Real.exp_log hP, Real.exp_le_exp]
    simpa only [mul_comm] using h₂

#print axioms rpow_mul_observationScale_pow_tendsto
#print axioms rpow_mul_rareMassScale_mul_sq_eventually_le
#print axioms rpow_mul_rareMassScale_le_of_eventually_le_mul_sq
#print axioms rareMassScale_eventually_rpow_bounds

end Journal.RateBridge
