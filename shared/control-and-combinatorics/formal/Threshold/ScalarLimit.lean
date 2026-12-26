import Threshold.Effort
import Threshold.Remainders

namespace Journal.Gaussian.Threshold

open Filter Set
open scoped Topology

noncomputable def finiteGain (σ ε R m z ω : ℝ) : ℝ :=
  finiteEffort σ R m z - ω * signalRadius σ ^ 2 * windowOverlap σ ε R m z

theorem finiteGain_zero {σ ε R z ω : ℝ} : finiteGain σ ε R 0 z ω = 0 := by
  simp [finiteGain, finiteEffort, windowOverlap, gaussianOverlap, rareDensity, overlapFactor]

theorem height_div_eq {σ R z : ℝ} :
    height σ R z / R = 2 * σ * (sourceLevel σ R / R) + z / R ^ 2 := by
  unfold height
  ring

theorem height_div_tendsto {ι : Type*} {l : Filter ι} {R z : ι → ℝ}
    (σ : ℝ) (hR : Tendsto R l atTop) (hz : Tendsto (fun n => z n / R n ^ 2) l (𝓝 0)) :
    Tendsto (fun n => height σ (R n) (z n) / R n) l (𝓝 (signalRadius σ)) := by
  have h := (((sourceLevel_div_tendsto σ).comp hR).const_mul (2 * σ)).add hz
  rw [add_zero, sourceSlope_height] at h
  exact h.congr fun _ => height_div_eq.symm

theorem finiteEffort_exp_eq {σ R x z : ℝ} (hb : 0 < sourceLevel σ R / R) :
    finiteEffort σ R (Real.exp x) z = height σ R z / R * Real.exp x *
      ((2 * σ / (sourceLevel σ R / R)) * (1 - Real.log (sourceLevel σ R / R)) -
        (2 * σ / (sourceLevel σ R / R)) * x - z) := by
  unfold finiteEffort
  rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem finiteEffort_at_limits {ι : Type*} {l : Filter ι} {R x z : ι → ℝ} {σ x₀ z₀ : ℝ}
    (hσ : 1 / 2 < σ) (hR : Tendsto R l atTop) (hx : Tendsto x l (𝓝 x₀)) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun n => finiteEffort σ (R n) (Real.exp (x n)) (z n)) l
      (𝓝 (signalRadius σ * Real.exp x₀ * (effortCoefficient σ * (1 - Real.log (rareSlope σ * Real.exp x₀)) - z₀))) := by
  have hRinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hR
  have hzR : Tendsto (fun n => z n / R n ^ 2) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, ← inv_pow, Function.comp_def, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using hz.mul (hRinv.pow 2)
  have hb := (sourceLevel_div_tendsto σ).comp hR
  have hC := tendsto_const_nhds.div hb (rareSlope_pos hσ).ne' (a := 2 * σ)
  have hm := Real.continuous_exp.continuousAt.tendsto.comp hx
  have hp := (hb.mul hm).log (mul_pos (rareSlope_pos hσ) (Real.exp_pos _)).ne'
  exact (((height_div_tendsto σ hR hzR).mul hm).mul
    ((hC.mul (tendsto_const_nhds.sub hp (a := 1))).sub hz) : Tendsto _ l _)

theorem crossoverAmplitude_factor (σ x z : ℝ) :
    crossoverAmplitude σ x z = crossoverAmplitude σ 0 0 *
      Real.exp (crossoverPower σ * Real.log (Real.exp x) - crossoverPower σ * z) := by
  simp only [crossoverAmplitude, Real.log_exp, zero_add, sub_zero, ← Real.exp_add]
  congr 1
  ring

theorem finiteGain_limit_upper {ι : Type*} {l : Filter ι} [l.NeBot]
    {R x z w : ι → ℝ} {σ ε x₀ z₀ ω u : ℝ}
    (hσ : 1 / 2 < σ) (hε : 0 < ε) (hω : 0 < ω)
    (hR : Tendsto R l atTop) (hx : Tendsto x l (𝓝 x₀)) (hz : Tendsto z l (𝓝 z₀))
    (hw : Tendsto w l (𝓝 ω))
    (hu : ∀ᶠ n in l, u ≤ finiteGain σ ε (R n) (Real.exp (x n)) (z n) (w n)) :
    u ≤ weightedScalarGain σ ω (Real.exp x₀) z₀ := by
  let L := fun n => scalarSize (x n) (z n)
  have hL : Tendsto L l (𝓝 (scalarSize x₀ z₀)) :=
    ((tendsto_const_nhds.add hx.abs (a := 1)).add hz.abs : Tendsto _ l _)
  have hRinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hR
  have hLR : Tendsto (fun n => L n / R n) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using hL.mul hRinv
  have hLR2 : Tendsto (fun n => L n / R n ^ 2) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, ← inv_pow, Function.comp_def, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using hL.mul (hRinv.pow 2)
  have hA : Tendsto (fun n => crossoverAmplitude σ (x n) (z n)) l
      (𝓝 (crossoverAmplitude σ x₀ z₀)) :=
    Real.continuous_exp.continuousAt.tendsto.comp (((hx.add_const (Real.log (phi 0))).sub hz).const_mul (crossoverPower σ))
  have hE := finiteEffort_at_limits hσ hR hx hz
  let E₀ := signalRadius σ * Real.exp x₀ *
    (effortCoefficient σ * (1 - Real.log (rareSlope σ * Real.exp x₀)) - z₀)
  let p₀ := crossoverAmplitude σ x₀ z₀
  have htrunc (W : ℝ) (hW : 0 ≤ W) : u ≤ E₀ - ω * signalRadius σ ^ 2 * p₀ * truncatedKernel σ W := by
    let D := fun n => remainderBound σ W (R n) (x n) (z n)
    have hsmall : Tendsto D l (𝓝 0) := by
      simpa only [remainderBound, D, L, Function.comp_def, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero] using
        ((hLR.pow 2).add ((log_div_tendsto.comp hR).pow 2)).const_mul (remainderConstant σ W ^ 2)
    have he := Real.continuous_exp.continuousAt.tendsto.comp hsmall.neg
    simp only [neg_zero, Real.exp_zero] at he
    have hlim := hE.sub ((((hw.mul_const (signalRadius σ ^ 2)).mul (he.mul hA)).mul_const
      (truncatedKernel σ W)))
    simp only [one_mul] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [hu, hR.eventually (eventually_gt_atTop (0 : ℝ)), (tendsto_order.mp hw).1 0 hω,
      center_window_eventually hσ hε hW hR hLR2] with n hn hRn hwn hwin
    have hpen := windowOverlap_center_lower hσ hRn hW hwin
      (fun _ hy => crossover_errors_le hσ hW hRn (x n) (z n) hy)
    have hcmp := mul_le_mul_of_nonneg_left hpen (mul_nonneg hwn.le (sq_nonneg (signalRadius σ)))
    unfold finiteGain at hn
    change u ≤ _ - (w n * signalRadius σ ^ 2 * (Real.exp (-D n) * crossoverAmplitude σ (x n) (z n))) * _
    change Real.exp (-D n) * crossoverAmplitude σ (x n) (z n) * truncatedKernel σ W ≤ _ at hpen
    nlinarith only [hcmp, hn]
  have hfinal : u ≤ E₀ - ω * signalRadius σ ^ 2 * p₀ * (∫ x, crossoverKernel (crossoverSlope σ) 1 x) := by
    have ht := tendsto_const_nhds.sub ((truncatedKernel_tendsto hσ).const_mul (ω * signalRadius σ ^ 2 * p₀)) (a := E₀)
    exact ge_of_tendsto ht ((eventually_ge_atTop (0 : ℝ)).mono htrunc)
  unfold weightedScalarGain scalarModeGain
  rw [crossoverConstant_centered hσ]
  dsimp only [p₀] at hfinal
  rw [crossoverAmplitude_factor] at hfinal
  dsimp [E₀] at hfinal
  nlinarith only [hfinal]

end Journal.Gaussian.Threshold
