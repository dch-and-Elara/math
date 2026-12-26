import Comparison.Cost

namespace Journal.Correction

open Journal.Gaussian Journal.Comparison MeasureTheory
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

noncomputable def displacementWeight (n v : Signal d) : ℝ := (1 + ‖n‖ ^ 2) * ‖v‖ ^ 2

@[fun_prop] theorem measurable_displacementWeight {T : Type*} [MeasurableSpace T] {n v : T → Signal d}
    (hn : Measurable n) (hv : Measurable v) : Measurable (fun z => displacementWeight (n z) (v z)) := by
  unfold displacementWeight
  fun_prop

private theorem noiseLikelihood_sub (n v : Signal d) :
    noiseLikelihood (n - v) =
      noiseLikelihood n * ENNReal.ofReal (Real.exp (⟪n, v⟫_ℝ - ‖v‖ ^ 2 / 2)) := by
  simpa only [sub_eq_add_neg, inner_neg_right, neg_neg, norm_neg] using
    noiseLikelihood_translate_ratio n (-v)

/-- Reverse likelihood comparison with a quadratic displacement error.
When the error is less than one the two likelihoods are comparable pointwise. -/
theorem noiseLikelihood_reference_le (n v : Signal d) :
    noiseLikelihood n ≤ ENNReal.ofReal (Real.exp 2) * noiseLikelihood (n - v) +
      noiseLikelihood n * ENNReal.ofReal (displacementWeight n v) := by
  by_cases h : 1 ≤ displacementWeight n v
  · have h' : 1 ≤ ENNReal.ofReal (displacementWeight n v) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h
    exact (le_mul_of_one_le_right zero_le h').trans (le_add_of_nonneg_left zero_le)
  · have hW : (1 + ‖n‖ ^ 2) * ‖v‖ ^ 2 ≤ 1 := (lt_of_not_ge h).le
    have hv : ‖v‖ ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg ‖n‖) (sq_nonneg ‖v‖)]
    have hn : ‖n‖ * ‖v‖ ≤ 1 := by
      have hsq : (‖n‖ * ‖v‖) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, one_pow]
        nlinarith [sq_nonneg ‖v‖]
      exact le_of_pow_le_pow_left₀ (by decide) zero_le_one hsq
    have hA : 0 ≤ 2 + (⟪n, v⟫_ℝ - ‖v‖ ^ 2 / 2) := by
      have hi := (abs_le.mp (abs_real_inner_le_norm n v)).1
      linarith only [hi, hn, hv]
    have he : 1 ≤ ENNReal.ofReal (Real.exp 2) *
        ENNReal.ofReal (Real.exp (⟪n, v⟫_ℝ - ‖v‖ ^ 2 / 2)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr hA)
    have hl : noiseLikelihood n ≤ ENNReal.ofReal (Real.exp 2) * noiseLikelihood (n - v) := by
      rw [noiseLikelihood_sub, mul_left_comm]
      exact le_mul_of_one_le_right zero_le he
    exact hl.trans (le_add_of_nonneg_right zero_le)

set_option maxHeartbeats 500000 in
/-- Reverse comparison on the unchanged static transcript, for arbitrary
nonnegative measurable tests including tests of the receiver mark. -/
theorem reference_lintegral_le (σ a : ℝ) (p : NonSignalingPolicy d)
    {δ : SenderMark d → Signal d} (hδ : Measurable δ)
    {f : Transcript d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f s ∂law σ p (affineAction a)) ≤
      ENNReal.ofReal (Real.exp 2) * (∫⁻ s, f s ∂law σ p (shiftedAction a δ)) +
      ∫⁻ s, ENNReal.ofReal (displacementWeight (noise (affineAction a) s) (δ (senderMark s))) * f s
        ∂law σ p (affineAction a) := by
  let E := ENNReal.ofReal (Real.exp 2)
  let n := noise (affineAction (d := d) a)
  let v := fun s => δ (senderMark s)
  let W := fun s => ENNReal.ofReal (displacementWeight (n s) (v s))
  let k := noise (shiftedAction a δ)
  have hn : Measurable n := measurable_noise (measurable_affineAction a)
  have hk : Measurable k := measurable_noise (measurable_shiftedAction a hδ)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (measurable_displacementWeight hn (hδ.comp measurable_senderMark))
  have hw₀ : Measurable (fun s => noiseLikelihood (n s)) := (noiseLikelihood_measurable d).comp hn
  have hw₁ : Measurable (fun s => noiseLikelihood (k s)) := (noiseLikelihood_measurable d).comp hk
  have hWf : Measurable (fun s => W s * f s) := hW.mul hf
  change (∫⁻ s, f s ∂(staticLaw σ p).withDensity (fun s => noiseLikelihood (n s))) ≤
    E * (∫⁻ s, f s ∂(staticLaw σ p).withDensity (fun s => noiseLikelihood (k s))) +
      ∫⁻ s, W s * f s ∂(staticLaw σ p).withDensity (fun s => noiseLikelihood (n s))
  rw [lintegral_withDensity_eq_lintegral_mul _ hw₀ hf, lintegral_withDensity_eq_lintegral_mul _ hw₁ hf,
    lintegral_withDensity_eq_lintegral_mul _ hw₀ hWf,
    ← lintegral_const_mul' E _ ENNReal.ofReal_ne_top]
  have hm : Measurable (fun s => E * (noiseLikelihood (k s) * f s)) := measurable_const.mul (hw₁.mul hf)
  simp only [Pi.mul_apply]
  rw [← lintegral_add_left hm]
  refine lintegral_mono fun s => ?_
  have hshift : k s = n s - v s := by
    simp only [k, n, v, noise, shiftedAction]
    abel
  have hs := noiseLikelihood_reference_le (n s) (v s)
  rw [← hshift] at hs
  change noiseLikelihood (n s) * f s ≤ E * (noiseLikelihood (k s) * f s) + noiseLikelihood (n s) * (W s * f s)
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  exact mul_le_mul' hs le_rfl

#print axioms noiseLikelihood_reference_le
#print axioms reference_lintegral_le

end Journal.Correction
