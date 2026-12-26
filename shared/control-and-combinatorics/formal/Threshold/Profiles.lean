import Gaussian.CrossoverIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

namespace Journal.Gaussian.Threshold

open Filter ProbabilityTheory
open scoped Topology

noncomputable abbrev phi : ℝ → ℝ := gaussianPDFReal 0 1

noncomputable def tariff (R : ℝ) : ℝ := Real.exp (-R ^ 2 / 2)

noncomputable def sourceLevel (σ R : ℝ) : ℝ :=
  rareSlope σ * R + sourceLogShift σ * Real.log R / R

noncomputable def sourceMass (σ R : ℝ) : ℝ := phi (sourceLevel σ R) / R

noncomputable def observationLevel (σ R : ℝ) : ℝ :=
  crossoverSlope σ * R + signalRadius σ * Real.log R / R

noncomputable def height (σ R z : ℝ) : ℝ := 2 * σ * sourceLevel σ R + z / R

noncomputable def sourceDensity (σ R s : ℝ) : ℝ :=
  phi (sourceLevel σ R + s / R) / phi (sourceLevel σ R)

noncomputable def centralDensity (σ R x : ℝ) : ℝ :=
  R * phi (observationLevel σ R + x / R) / (tariff R * sourceMass σ R)

noncomputable def rareDensity (σ R m z x : ℝ) : ℝ :=
  (R * m) / tariff R * phi (observationLevel σ R + x / R - height σ R z)

noncomputable def centralError (σ R x : ℝ) : ℝ :=
  ((sourceLogShift σ * Real.log R) ^ 2 - (signalRadius σ * Real.log R + x) ^ 2) /
    (2 * R ^ 2)

noncomputable def rareError (R z x : ℝ) : ℝ := -((x - z - Real.log R) ^ 2) / (2 * R ^ 2)

theorem phi_pos (x : ℝ) : 0 < phi x := gaussianPDFReal_pos 0 1 x (by norm_num)

theorem phi_eq (x : ℝ) : phi x = phi 0 * Real.exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal, div_eq_mul_inv]

theorem phi_ratio (x y : ℝ) : phi x / phi y = Real.exp ((y ^ 2 - x ^ 2) / 2) := by
  rw [phi_eq x, phi_eq y, mul_div_mul_left _ _ (phi_pos 0).ne', ← Real.exp_sub]
  congr 1
  ring

theorem sourceSlope_height (σ : ℝ) : 2 * σ * rareSlope σ = signalRadius σ := by
  unfold rareSlope signalRadius
  ring

theorem sourceShift_height {σ : ℝ} (hσ : 1 / 2 < σ) :
    2 * σ * sourceLogShift σ = signalRadius σ + 1 := by
  unfold sourceLogShift
  have hp : 2 * σ ≠ 0 := by linarith
  field_simp

theorem logShift_balance {σ : ℝ} (hσ : 1 / 2 < σ) :
    rareSlope σ * sourceLogShift σ = signalRadius σ * crossoverSlope σ - 2 := by
  have hσ₀ : 0 < σ := by linarith
  have hd : 0 < 4 * σ ^ 2 - 1 := by nlinarith
  unfold sourceLogShift crossoverSlope signalRadius rareSlope
  field_simp
  ring

theorem observationScale_tariff {R : ℝ} (hR : 0 ≤ R) : observationScale (tariff R) = R := by
  unfold observationScale tariff
  rw [Real.log_div one_ne_zero (Real.exp_pos _).ne', Real.log_one, Real.log_exp]
  rw [show 2 * (0 - -(R ^ 2) / 2) = R ^ 2 by ring, Real.sqrt_sq hR]

theorem tariff_observationScale {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : tariff (observationScale t) = t := by
  have hl : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((le_div_iff₀ ht).mpr (by simpa using ht1))
  unfold tariff observationScale
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) hl), Real.log_div one_ne_zero ht.ne', Real.log_one]
  rw [show -(2 * (0 - Real.log t)) / 2 = Real.log t by ring, Real.exp_log ht]

theorem sourceLevel_eq (σ t : ℝ) : sourceLevel σ (observationScale t) = sourceThreshold σ t := rfl

theorem sourceMass_eq (σ t : ℝ) : sourceMass σ (observationScale t) = rareMassScale σ t := rfl

theorem sourceDensity_eq {σ R : ℝ} (hR : 0 < R) (s : ℝ) :
    sourceDensity σ R s = Real.exp (-(sourceLevel σ R / R) * s - s ^ 2 / (2 * R ^ 2)) := by
  rw [sourceDensity, phi_ratio]
  congr 1
  field_simp
  ring

theorem sourceDensity_le {σ R : ℝ} (hR : 0 < R) (s : ℝ) :
    sourceDensity σ R s ≤ Real.exp (-(sourceLevel σ R / R) * s) := by
  rw [sourceDensity_eq hR]
  exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))

theorem centralDensity_eq {σ R : ℝ} (hσ : 1 / 2 < σ) (hR : 0 < R) (x : ℝ) :
    centralDensity σ R x = Real.exp (-crossoverSlope σ * x + centralError σ R x) := by
  rw [centralDensity, sourceMass, tariff,
    show R * phi (observationLevel σ R + x / R) /
        (Real.exp (-(R ^ 2) / 2) * (phi (sourceLevel σ R) / R)) =
      (R ^ 2 / Real.exp (-(R ^ 2) / 2)) * (phi (observationLevel σ R + x / R) / phi (sourceLevel σ R)) by
      field_simp [hR.ne', (phi_pos _).ne', (Real.exp_pos _).ne']]
  rw [phi_ratio]
  have hsqexp : R ^ 2 = Real.exp (2 * Real.log R) := by
    rw [show (2 : ℝ) * Real.log R = (2 : ℕ) * Real.log R by norm_num, Real.exp_natCast_mul, Real.exp_log hR]
  conv_lhs =>
    lhs
    lhs
    rw [hsqexp]
  rw [← Real.exp_sub, ← Real.exp_add]
  congr 1
  have hsq := crossover_identity hσ
  have hshift := logShift_balance hσ
  apply sub_eq_zero.mp
  calc
    _ = (1 + rareSlope σ ^ 2 - crossoverSlope σ ^ 2) * (R ^ 2 / 2) +
        (2 + rareSlope σ * sourceLogShift σ - signalRadius σ * crossoverSlope σ) * Real.log R := by
      unfold observationLevel sourceLevel centralError
      field_simp [hR.ne']
      ring
    _ = 0 := by rw [hsq, hshift]; ring

theorem observation_minus_height {σ R : ℝ} (hσ : 1 / 2 < σ) (hR : 0 < R) (z x : ℝ) :
    observationLevel σ R + x / R - height σ R z = -R + (x - z - Real.log R) / R := by
  unfold observationLevel height sourceLevel crossoverSlope
  have h₁ := sourceSlope_height σ
  have h₂ := sourceShift_height hσ
  field_simp
  linear_combination -R ^ 2 * h₁ - Real.log R * h₂

theorem rareDensity_eq {σ R : ℝ} (hσ : 1 / 2 < σ) (hR : 0 < R) (m z x : ℝ) :
    rareDensity σ R m z x = m * phi 0 * Real.exp (x - z + rareError R z x) := by
  rw [rareDensity, observation_minus_height hσ hR, phi_eq, tariff,
    show R * m / Real.exp (-(R ^ 2) / 2) * (phi 0 * Real.exp (-((-R + (x - z - Real.log R) / R) ^ 2) / 2)) =
      m * phi 0 * (R * (Real.exp (-((-R + (x - z - Real.log R) / R) ^ 2) / 2) / Real.exp (-(R ^ 2) / 2))) by ring,
    ← Real.exp_sub]
  rw [show R * Real.exp (-((-R + (x - z - Real.log R) / R) ^ 2) / 2 - -(R ^ 2) / 2) =
    Real.exp (Real.log R + (-((-R + (x - z - Real.log R) / R) ^ 2) / 2 - -(R ^ 2) / 2)) by
    rw [Real.exp_add, Real.exp_log hR]]
  congr 2
  unfold rareError
  field_simp
  ring

theorem observationScale_tendsto : Tendsto observationScale cheapLimit atTop := by
  have hlog : Tendsto (fun t : ℝ => Real.log (1 / t)) cheapLimit atTop := by
    have hh : Tendsto Real.log cheapLimit atBot := Real.tendsto_log_nhdsGT_zero
    have h := tendsto_neg_atBot_atTop.comp hh
    apply h.congr'
    filter_upwards [eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ hp _ => hp⟩] with t ht
    rw [Real.log_div one_ne_zero ht.ne', Real.log_one, zero_sub]
    rfl
  exact Real.tendsto_sqrt_atTop.comp (hlog.const_mul_atTop (by norm_num : (0 : ℝ) < 2))

theorem log_div_tendsto : Tendsto (fun R : ℝ => Real.log R / R) atTop (𝓝 0) := by
  exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

theorem sourceLevel_div_tendsto (σ : ℝ) :
    Tendsto (fun R : ℝ => sourceLevel σ R / R) atTop (𝓝 (rareSlope σ)) := by
  have hsmall : Tendsto (fun R : ℝ => (sourceLogShift σ * (Real.log R / R)) * R⁻¹) atTop (𝓝 0) := by
    simpa using (log_div_tendsto.const_mul (sourceLogShift σ)).mul tendsto_inv_atTop_zero
  have h := tendsto_const_nhds.add hsmall (a := rareSlope σ)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  unfold sourceLevel
  field_simp

end Journal.Gaussian.Threshold
