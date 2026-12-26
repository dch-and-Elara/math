import Threshold.Crossover

namespace Journal.Gaussian.Achieve

open Filter Threshold
open scoped Topology

/-- The reference Gaussian density of variance `1 + v`, with weight `β`. -/
noncomputable def referenceLaw (β v y : ℝ) : ℝ :=
  β * (Real.sqrt (1 + v))⁻¹ * phi (y / Real.sqrt (1 + v))

/-- The translated standard Gaussian density with the actual active mass. -/
noncomputable def activeLaw (σ R w m z y : ℝ) : ℝ :=
  w * m * sourceMass σ R * phi (y - height σ R z)

noncomputable def crossoverLocation (σ R x : ℝ) : ℝ := observationLevel σ R + x / R

noncomputable def referenceProfile (σ R β v x : ℝ) : ℝ :=
  R / (tariff R * sourceMass σ R) * referenceLaw β v (crossoverLocation σ R x)

noncomputable def referenceSlope (σ R v : ℝ) : ℝ := observationLevel σ R / R / (1 + v)

noncomputable def referenceIntercept (σ R v : ℝ) : ℝ :=
  centralError σ R 0 + (observationLevel σ R / R) ^ 2 * (R ^ 2 * v) / (2 * (1 + v))

theorem referenceProfile_eq {σ R β v : ℝ} (hσ : 1 / 2 < σ) (hR : 0 < R)
    (hv : 0 < 1 + v) (x : ℝ) :
    referenceProfile σ R β v x =
      β / Real.sqrt (1 + v) * Real.exp (referenceIntercept σ R v -
        referenceSlope σ R v * x - x ^ 2 / (2 * R ^ 2 * (1 + v))) := by
  let Y := observationLevel σ R
  let q := 1 + v
  have hq : 0 < q := hv
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  let d := (Y / R) ^ 2 * (R ^ 2 * v) / (2 * q) - Y / R / q * x - x ^ 2 / (2 * R ^ 2 * q)
  have hphi : phi ((Y + x / R) / Real.sqrt q) = phi Y * Real.exp d := by
    have he := phi_ratio ((Y + x / R) / Real.sqrt q) Y
    rw [div_eq_iff (phi_pos Y).ne'] at he
    rw [he, mul_comm (phi Y)]
    congr 2
    rw [div_pow, Real.sq_sqrt hq.le]
    dsimp only [d, q]
    field_simp [hR.ne', hv.ne']
    ring
  calc
    _ = β / Real.sqrt q * centralDensity σ R 0 * Real.exp d := by
      unfold referenceProfile referenceLaw crossoverLocation centralDensity
      change _ * (β * (Real.sqrt q)⁻¹ * phi ((Y + x / R) / Real.sqrt q)) = _
      rw [hphi, zero_div, add_zero]
      ring
    _ = _ := by
      rw [centralDensity_eq hσ hR, mul_assoc, ← Real.exp_add, mul_zero, zero_add]
      unfold referenceIntercept referenceSlope
      congr 2
      dsimp [Y, d, q]
      ring

theorem activeProfile_eq {σ R w m z : ℝ} (hR : 0 < R) (x : ℝ) :
    R / (tariff R * sourceMass σ R) * activeLaw σ R w m z (crossoverLocation σ R x) =
      rareDensity σ R (w * m) z x := by
  unfold activeLaw crossoverLocation rareDensity
  have hP : 0 < sourceMass σ R := div_pos (phi_pos _) hR
  field_simp [(Real.exp_pos (-(R ^ 2) / 2)).ne', hP.ne']

theorem observationLevel_ratio_limit (σ : ℝ) :
    Tendsto (fun R => observationLevel σ R / R) atTop (𝓝 (crossoverSlope σ)) := by
  have hsmall : Tendsto (fun R : ℝ => (signalRadius σ * (Real.log R / R)) * R⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (log_div_tendsto.const_mul (signalRadius σ)).mul tendsto_inv_atTop_zero
  have h := tendsto_const_nhds.add hsmall (a := crossoverSlope σ)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  unfold observationLevel
  field_simp

theorem height_ratio_limit (σ z : ℝ) :
    Tendsto (fun R => height σ R z / R) atTop (𝓝 (signalRadius σ)) := by
  have hz : Tendsto (fun R : ℝ => z * R⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul z
  have h := ((sourceLevel_div_tendsto σ).const_mul (2 * σ)).add hz
  rw [add_zero, sourceSlope_height] at h
  apply h.congr
  intro R
  unfold height
  simp only [div_eq_mul_inv]
  ring

theorem variance_tendsto_zero {ι : Type*} {l : Filter ι} {R v : ι → ℝ}
    (hR : Tendsto R l atTop) (hvar : Tendsto (fun i => R i ^ 2 * v i) l (𝓝 0)) :
    Tendsto v l (𝓝 0) := by
  have hinv : Tendsto (fun i => (R i)⁻¹ ^ 2) l (𝓝 0) := by
    simpa only [Function.comp_def, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hR).pow 2
  have hm := hvar.mul hinv
  rw [mul_zero] at hm
  apply hm.congr'
  filter_upwards [hR.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
  rw [inv_pow]
  field_simp [hi.ne']

theorem referenceSlope_tendsto {ι : Type*} {l : Filter ι} {R v : ι → ℝ} (σ : ℝ)
    (hR : Tendsto R l atTop) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun i => referenceSlope σ (R i) (v i)) l (𝓝 (crossoverSlope σ)) := by
  have hq := tendsto_const_nhds.add hv (a := (1 : ℝ))
  rw [add_zero] at hq
  have h := ((observationLevel_ratio_limit σ).comp hR).div hq one_ne_zero
  rw [div_one] at h
  exact h.congr fun _ => rfl

theorem referenceIntercept_tendsto {ι : Type*} {l : Filter ι} {R v : ι → ℝ} (σ : ℝ)
    (hR : Tendsto R l atTop) (hvar : Tendsto (fun i => R i ^ 2 * v i) l (𝓝 0)) :
    Tendsto (fun i => referenceIntercept σ (R i) (v i)) l (𝓝 0) := by
  have hl := log_div_tendsto.comp hR
  have hc : Tendsto (fun i => centralError σ (R i) 0) l (𝓝 0) := by
    have h := (((hl.const_mul (sourceLogShift σ)).pow 2).sub
      ((hl.const_mul (signalRadius σ)).pow 2)).div_const 2
    simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, zero_div] at h
    apply h.congr
    intro i
    unfold centralError
    simp only [Function.comp_def, add_zero, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    ring
  have hq := ((variance_tendsto_zero hR hvar).const_add (1 : ℝ)).const_mul 2
  rw [add_zero, mul_one] at hq
  have hy := (((observationLevel_ratio_limit σ).comp hR).pow 2).mul hvar
  rw [mul_zero] at hy
  simpa only [referenceIntercept, zero_div, add_zero, Function.comp_def, Pi.div_apply] using
    hc.add (hy.div hq (by norm_num))

theorem rareError_tendsto {ι : Type*} {l : Filter ι} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (z x : ℝ) :
    Tendsto (fun i => rareError (R i) z x) l (𝓝 0) := by
  have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hR
  have h := (((hinv.const_mul (x - z)).sub (log_div_tendsto.comp hR)).pow 2).neg.div_const 2
  simp only [mul_zero, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div] at h
  apply h.congr
  intro i
  unfold rareError
  simp only [Function.comp_def, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

end Journal.Gaussian.Achieve
