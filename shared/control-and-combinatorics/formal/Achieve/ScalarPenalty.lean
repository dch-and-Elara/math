import Achieve.Overlap

namespace Journal.Gaussian.Achieve

open Filter MeasureTheory Threshold
open scoped Topology

theorem overlapLimit_integral_eq {σ β w m : ℝ}
    (hσ : 1 / 2 < σ) (hβ : 0 < β) (hwm : 0 < w * m) (z : ℝ) :
    (∫ x, overlapLimit σ β w m z x) =
      β ^ (1 - crossoverPower σ) * (w * m) ^ crossoverPower σ *
        Real.exp (-crossoverPower σ * z) * (∫ x, crossoverKernel (crossoverSlope σ) (phi 0) x) := by
  let a := signalRadius σ
  let c := crossoverSlope σ
  let θ := crossoverPower σ
  let D := Real.log β - Real.log (w * m) + z
  let d := D / a
  let E := (1 - θ) * Real.log β + θ * Real.log (w * m) - θ * z
  have ha : 0 < a := by dsimp [a]; linarith [signalRadius_gt_two hσ]
  have hθa : θ * a = c := crossover_power_identity hσ
  have had : a * d = D := by dsimp [d]; field_simp
  have hcd : c * d = θ * D := by rw [← hθa, mul_assoc, had]
  have hsplit : a * d = c * d + d := by dsimp [a, c, crossoverSlope]; ring
  have hleft : Real.log β - c * d = E := by dsimp only [D, E] at *; nlinarith only [hcd]
  have hright : Real.log (w * m) + d - z = E := by
    dsimp only [D, E] at *
    nlinarith only [had, hcd, hsplit]
  have hprofile (x : ℝ) : overlapLimit σ β w m z (d + x) =
      Real.exp E * crossoverKernel c (phi 0) x := by
    have hA : β * Real.exp (-c * (d + x)) = Real.exp E * Real.exp (-c * x) := by
      calc
        _ = Real.exp (Real.log β + (-c * (d + x))) := by rw [Real.exp_add, Real.exp_log hβ]
        _ = _ := by rw [← Real.exp_add, ← hleft]; congr 1; ring
    have hB : w * m * phi 0 * Real.exp (d + x - z) = Real.exp E * (phi 0 * Real.exp x) := by
      calc
        _ = phi 0 * Real.exp (Real.log (w * m) + (d + x - z)) := by
          rw [Real.exp_add, Real.exp_log hwm]; ring
        _ = _ := by
          rw [show Real.log (w * m) + (d + x - z) = (Real.log (w * m) + d - z) + x by ring,
            hright, Real.exp_add]
          ring
    change overlapFactor (β * Real.exp (-c * (d + x)))
      (w * m * phi 0 * Real.exp (d + x - z)) = _
    rw [hA, hB, overlap_homogeneous (Real.exp_pos _) (Real.exp_pos _) (mul_pos (phi_pos _) (Real.exp_pos _))]
    rfl
  rw [← integral_add_left_eq_self (μ := volume) (overlapLimit σ β w m z) d]
  simp_rw [hprofile, integral_const_mul]
  rw [Real.rpow_def_of_pos hβ, Real.rpow_def_of_pos hwm, ← Real.exp_add, ← Real.exp_add]
  congr 2
  dsimp [E, θ]
  ring

/-- The one-dimensional physical tracking penalty in the gain normalization. -/
noncomputable def normalizedOverlapPenalty (σ R β w m v z : ℝ) : ℝ :=
  height σ R z ^ 2 / (tariff R * sourceMass σ R) *
    ∫ y, overlapFactor (referenceLaw β v y) (activeLaw σ R w m z y)

theorem normalizedOverlapPenalty_eq_profile {σ R β w m v z : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hwm : 0 < w * m) (hv : 0 < 1 + v) :
    normalizedOverlapPenalty σ R β w m v z = (height σ R z / R) ^ 2 *
      ∫ x, overlapProfile σ R β w m v z x := by
  let f := fun y => overlapFactor (referenceLaw β v y) (activeLaw σ R w m z y)
  let k := R / (tariff R * sourceMass σ R)
  let Y := observationLevel σ R
  have hP : 0 < sourceMass σ R := div_pos (phi_pos _) hR
  have ht : 0 < tariff R := Real.exp_pos _
  have hk := div_pos hR (mul_pos ht hP)
  have htranslate : (∫ x, f (Y + x / R)) = R * ∫ y, f y := by
    have h := Measure.integral_comp_div (fun x : ℝ => f (Y + x)) R
    rw [abs_of_pos hR, smul_eq_mul, integral_add_left_eq_self (μ := volume) f Y] at h
    exact h
  have hprofile (x : ℝ) : overlapProfile σ R β w m v z x = k * f (Y + x / R) := by
    unfold overlapProfile
    rw [← activeProfile_eq hR x]
    change overlapFactor (k * referenceLaw β v (Y + x / R)) (k * activeLaw σ R w m z (Y + x / R)) = _
    apply overlap_homogeneous hk
    · exact mul_pos (mul_pos hβ (inv_pos.mpr (Real.sqrt_pos.mpr hv))) (phi_pos _)
    · exact mul_pos (mul_pos hwm hP) (phi_pos _)
  unfold normalizedOverlapPenalty
  simp_rw [hprofile]
  rw [integral_const_mul, htranslate]
  dsimp [k, f]
  field_simp [hR.ne', ht.ne', hP.ne']

/-- Section 3's exact one-dimensional Gaussian overlap limit. Only the decay of
`R² * v` is needed for the variance parameter, since it implies eventual positive
variance and convergence of the normalization and the tangent slope. -/
theorem normalizedOverlapPenalty_tendsto_of_scale {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {R mass v : ι → ℝ} {σ β w m : ℝ}
    (hσ : 1 / 2 < σ) (hβ : 0 < β) (hw : 0 < w) (hm : 0 < m)
    (hR : Tendsto R l atTop) (hmass : Tendsto mass l (𝓝 m))
    (hv : Tendsto (fun i => R i ^ 2 * v i) l (𝓝 0)) (z : ℝ) :
    Tendsto (fun i => normalizedOverlapPenalty σ (R i) β w (mass i) (v i) z) l
      (𝓝 (crossoverConstant σ * β ^ (1 - crossoverPower σ) *
        (w * m) ^ crossoverPower σ * Real.exp (-crossoverPower σ * z))) := by
  have hp := overlapProfile_integral_tendsto hσ hβ hw hm hR hmass hv z
  have hh := ((height_ratio_limit σ z).comp hR).pow 2
  have h := hh.mul hp
  rw [overlapLimit_integral_eq hσ hβ (mul_pos hw hm) z] at h
  have hco : signalRadius σ ^ 2 * (β ^ (1 - crossoverPower σ) * (w * m) ^ crossoverPower σ *
      Real.exp (-crossoverPower σ * z) * (∫ x, crossoverKernel (crossoverSlope σ) (phi 0) x)) =
        crossoverConstant σ * β ^ (1 - crossoverPower σ) *
          (w * m) ^ crossoverPower σ * Real.exp (-crossoverPower σ * z) := by
    unfold crossoverConstant
    ring
  rw [hco] at h
  apply h.congr'
  have hq := (variance_tendsto_zero hR hv).const_add (1 : ℝ)
  rw [add_zero] at hq
  filter_upwards [hR.eventually (eventually_gt_atTop (0 : ℝ)), (tendsto_order.mp hmass).1 0 hm,
    (tendsto_order.mp hq).1 0 zero_lt_one] with i hRi hmi hqi
  exact (normalizedOverlapPenalty_eq_profile hRi hβ (mul_pos hw hmi) hqi).symm

theorem normalizedOverlapPenalty_tendsto {mass v : ℝ → ℝ} {σ β w m : ℝ}
    (hσ : 1 / 2 < σ) (hβ : 0 < β) (hw : 0 < w) (hm : 0 < m)
    (hmass : Tendsto mass atTop (𝓝 m))
    (hv : Tendsto (fun R => R ^ 2 * v R) atTop (𝓝 0)) (z : ℝ) :
    Tendsto (fun R => normalizedOverlapPenalty σ R β w (mass R) (v R) z) atTop
      (𝓝 (crossoverConstant σ * β ^ (1 - crossoverPower σ) *
        (w * m) ^ crossoverPower σ * Real.exp (-crossoverPower σ * z))) :=
  normalizedOverlapPenalty_tendsto_of_scale (R := id) hσ hβ hw hm tendsto_id hmass hv z

end Journal.Gaussian.Achieve
