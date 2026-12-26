import Comparison.Cross

namespace Journal.ComparisonBound

open Journal.Gaussian Journal.Comparison MeasureTheory
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

noncomputable def tilt (n v : Signal d) : ℝ :=
  Real.exp (-⟪n, v⟫_ℝ - ‖v‖ ^ 2 / 2)

noncomputable def noiseCorrection (β : ℝ) (u v n : Signal d) : Signal d :=
  β • v + (1 - tilt n v) • ((1 - β) • u - β • (n + v))

@[fun_prop] theorem measurable_tilt {T : Type*} [MeasurableSpace T] {n v : T → Signal d}
    (hn : Measurable n) (hv : Measurable v) : Measurable (fun x => tilt (n x) (v x)) := by
  unfold tilt
  fun_prop

@[fun_prop] theorem measurable_noiseCorrection {T : Type*} [MeasurableSpace T]
    (β : ℝ) {u v n : T → Signal d} (hu : Measurable u) (hv : Measurable v) (hn : Measurable n) :
    Measurable (fun x => noiseCorrection β (u x) (v x) (n x)) := by
  unfold noiseCorrection
  fun_prop

private theorem abs_one_sub_exp_le (x : ℝ) : |1 - Real.exp x| ≤ |x| * (1 + Real.exp x) := by
  by_cases hx : 0 ≤ x
  · have hpos := (Real.exp_pos x).le
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) hpos
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    rw [abs_of_nonneg hx, abs_of_nonpos (sub_nonpos.mpr (Real.one_le_exp_iff.mpr hx))]
    linarith
  · have hx' := le_of_not_ge hx
    rw [abs_of_nonpos hx', abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx'))]
    have h := mul_nonneg (neg_nonneg.mpr hx') (Real.exp_pos x).le
    linarith [Real.add_one_le_exp x]

private theorem sq_add_le (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

private theorem norm_add_sq_le (x y : Signal d) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans (sq_add_le _ _)

set_option maxHeartbeats 600000 in
private theorem correction_envelope (β h : ℝ) (hβ : |1 - β| ≤ 1) (hh : 0 ≤ h)
    (u v n : Signal d) (hv : ‖v‖ ≤ h) :
    ‖noiseCorrection β u v n‖ ^ 2 ≤
      10 * ((β ^ 2 + ‖u‖ ^ 2) * ‖v‖ ^ 2) * (1 + ‖n‖ + h) ^ 4 * (1 + tilt n v ^ 2) := by
  let B := 1 + ‖n‖ + h
  let L := tilt n v
  let Z := (1 - β) • u - β • (n + v)
  let P := (β ^ 2 + ‖u‖ ^ 2) * ‖v‖ ^ 2
  have hB : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg n]
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hL : 0 ≤ L := (Real.exp_pos _).le
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hn : ‖n + v‖ ≤ B := (norm_add_le n v).trans (by dsimp [B]; linarith)
  have hu : ‖(1 - β) • u‖ ≤ ‖u‖ * B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hβ (norm_nonneg u)).trans (by
      simpa only [one_mul, mul_one] using mul_le_mul_of_nonneg_left hB (norm_nonneg u))
  have hn' : ‖β • (n + v)‖ ≤ |β| * B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg β)
  have hZ : ‖Z‖ ^ 2 ≤ 2 * (β ^ 2 + ‖u‖ ^ 2) * B ^ 2 := by
    have hz : ‖Z‖ ≤ ‖u‖ * B + |β| * B := (norm_sub_le _ _).trans (add_le_add hu hn')
    calc
      _ ≤ (‖u‖ * B + |β| * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz _
      _ ≤ 2 * ((‖u‖ * B) ^ 2 + (|β| * B) ^ 2) := sq_add_le _ _
      _ = _ := by rw [mul_pow, mul_pow, sq_abs]; ring
  let A := -⟪n, v⟫_ℝ - ‖v‖ ^ 2 / 2
  have ha : |A| ≤ B * ‖v‖ := by
    have hh' : ‖v‖ ^ 2 / 2 ≤ h * ‖v‖ := by
      nlinarith [mul_le_mul_of_nonneg_right hv (norm_nonneg v)]
    calc
      |A| ≤ |⟪n, v⟫_ℝ| + ‖v‖ ^ 2 / 2 := by
        have ha' := abs_sub_le (-⟪n, v⟫_ℝ) 0 (‖v‖ ^ 2 / 2)
        simp only [sub_zero, zero_sub, abs_neg] at ha'
        rw [abs_of_nonneg (div_nonneg (sq_nonneg ‖v‖) (by norm_num : (0 : ℝ) ≤ 2))] at ha'
        exact ha'
      _ ≤ ‖n‖ * ‖v‖ + h * ‖v‖ := add_le_add (abs_real_inner_le_norm _ _) hh'
      _ ≤ B * ‖v‖ := by dsimp [B]; nlinarith [norm_nonneg v]
  have hdiff : (1 - L) ^ 2 ≤ 2 * (B ^ 2 * ‖v‖ ^ 2) * (1 + L ^ 2) := by
    have hb : |1 - L| ≤ (B * ‖v‖) * (1 + L) :=
      (abs_one_sub_exp_le A).trans (mul_le_mul_of_nonneg_right ha (by positivity))
    calc
      _ = |1 - L| ^ 2 := (sq_abs _).symm
      _ ≤ ((B * ‖v‖) * (1 + L)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb _
      _ ≤ (B * ‖v‖) ^ 2 * (2 * (1 ^ 2 + L ^ 2)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (sq_add_le _ _) (sq_nonneg _)
      _ = _ := by ring
  have hmain : 2 * ((1 - L) ^ 2 * ‖Z‖ ^ 2) ≤ 8 * P * B ^ 4 * (1 + L ^ 2) := by
    calc
      _ ≤ 2 * ((2 * (B ^ 2 * ‖v‖ ^ 2) * (1 + L ^ 2)) * (2 * (β ^ 2 + ‖u‖ ^ 2) * B ^ 2)) := by
        gcongr
      _ = _ := by dsimp [P]; ring
  have hbase : 2 * (β ^ 2 * ‖v‖ ^ 2) ≤ 2 * P * B ^ 4 * (1 + L ^ 2) := by
    calc
      _ ≤ 2 * P := by dsimp [P]; gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ _ := by
        exact ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB))).trans
          (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg L)))
  change ‖β • v + (1 - L) • Z‖ ^ 2 ≤ _
  refine (norm_add_sq_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith only [hmain, hbase]

private theorem lintegral_tilt_sq (v : Signal d) {f : Signal d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ n, ENNReal.ofReal (tilt n v ^ 2) * f n ∂sourceLaw d 1) =
      ENNReal.ofReal (Real.exp (‖v‖ ^ 2)) * ∫⁻ n, f (n - (2 : ℝ) • v) ∂sourceLaw d 1 := by
  let C := ENNReal.ofReal (Real.exp (‖v‖ ^ 2))
  have hleft : Measurable (fun n => ENNReal.ofReal (tilt n v ^ 2) * f n) := by fun_prop
  have hright : Measurable (fun n => C * f (n - (2 : ℝ) • v)) := by fun_prop
  change _ = C * _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    physical_noise_test hleft, physical_noise_test hright]
  let g : Signal d → ℝ≥0∞ := fun n => noiseLikelihood n * (C * f (n - (2 : ℝ) • v))
  change _ = ∫⁻ n, g n ∂volume
  rw [← lintegral_add_right_eq_self (μ := volume) g ((2 : ℝ) • v)]
  refine lintegral_congr fun n => ?_
  simp only [← mul_assoc, tilt, noiseLikelihood_ratio_sq, g, C, add_sub_cancel_right]
  ac_rfl

noncomputable def fourthMoment (d : ℕ) : ℝ :=
  ∫ n : Signal d, (1 + ‖n‖ ^ 4) ∂sourceLaw d 1

private theorem fourthMoment_integrable (d : ℕ) :
    Integrable (fun n : Signal d => 1 + ‖n‖ ^ 4) (sourceLaw d 1) := by
  let := sourceLaw_isGaussian d 1
  have hp : MemLp (id : Signal d → Signal d) 4 (sourceLaw d 1) :=
    ProbabilityTheory.IsGaussian.memLp_id _ _ (by simp)
  exact (integrable_const 1).add (hp.integrable_norm_pow (by decide))

private theorem fourthMoment_nonneg (d : ℕ) : 0 ≤ fourthMoment d :=
  integral_nonneg fun _ => by positivity

/-- The constant depends on the signal dimension and the clipping radius.
The only exponential dependence on the radius is `exp (h^2)`. -/
noncomputable def gaussianConstant (d : ℕ) (h : ℝ) : ℝ :=
  81920 * fourthMoment d * (1 + h ^ 4) * Real.exp (h ^ 2)

theorem gaussianConstant_nonneg (d : ℕ) (h : ℝ) : 0 ≤ gaussianConstant d h := by
  unfold gaussianConstant
  have := fourthMoment_nonneg d
  positivity

private theorem polynomial_envelope {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    (1 + x + 3 * h) ^ 4 ≤ 4096 * (1 + h ^ 4) * (1 + x ^ 4) := by
  have h₁ : 1 + x + 3 * h ≤ (2 * max 1 x) * (4 * max 1 h) := by
    have h₂ : 1 + x + 3 * h ≤ (1 + x) * (1 + 3 * h) := by
      nlinarith [mul_nonneg hx hh]
    refine h₂.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · linarith [le_max_left (1 : ℝ) x, le_max_right (1 : ℝ) x]
    · linarith [le_max_left (1 : ℝ) h, le_max_right (1 : ℝ) h]
  have hm (z : ℝ) : (max 1 z) ^ 4 ≤ 1 + z ^ 4 := by
    rcases le_total z 1 with hz | hz
    · rw [max_eq_left hz, one_pow]; exact le_add_of_nonneg_right (by positivity)
    · rw [max_eq_right hz]; linarith
  calc
    _ ≤ ((2 * max 1 x) * (4 * max 1 h)) ^ 4 := pow_le_pow_left₀ (by positivity) h₁ _
    _ = 4096 * (max 1 h) ^ 4 * (max 1 x) ^ 4 := by ring
    _ ≤ _ := by gcongr <;> apply hm

private theorem lintegral_polynomial (h : ℝ) (hh : 0 ≤ h) (z : Signal d) (hz : ‖z‖ ≤ 2 * h) :
    (∫⁻ n, ENNReal.ofReal ((1 + ‖n - z‖ + h) ^ 4) ∂sourceLaw d 1) ≤
      ENNReal.ofReal (4096 * (1 + h ^ 4) * fourthMoment d) := by
  calc
    _ ≤ ∫⁻ n : Signal d, ENNReal.ofReal (4096 * (1 + h ^ 4) * (1 + ‖n‖ ^ 4)) ∂sourceLaw d 1 := by
      refine lintegral_mono fun n => ENNReal.ofReal_le_ofReal ?_
      have hn : 1 + ‖n - z‖ + h ≤ 1 + ‖n‖ + 3 * h := by linarith [norm_sub_le n z]
      exact (pow_le_pow_left₀ (by positivity) hn _).trans (polynomial_envelope (norm_nonneg _) hh)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((fourthMoment_integrable d).const_mul _)
        (ae_of_all _ fun _ => by positivity), integral_const_mul]
      rfl

set_option maxHeartbeats 600000 in
/-- Conditional Gaussian bound at a fixed sender action and fixed displacement. -/
theorem noise_lintegral_correction_sq (β h : ℝ) (hβ : |1 - β| ≤ 1) (hh : 0 ≤ h)
    (u v : Signal d) (hv : ‖v‖ ≤ h) :
    (∫⁻ n, ENNReal.ofReal (‖noiseCorrection β u v n‖ ^ 2) ∂sourceLaw d 1) ≤
      ENNReal.ofReal (gaussianConstant d h * ((β ^ 2 + ‖u‖ ^ 2) * ‖v‖ ^ 2)) := by
  let P := (β ^ 2 + ‖u‖ ^ 2) * ‖v‖ ^ 2
  let M := 4096 * (1 + h ^ 4) * fourthMoment d
  let E := Real.exp (h ^ 2)
  let f : Signal d → ℝ≥0∞ := fun n => ENNReal.ofReal ((1 + ‖n‖ + h) ^ 4)
  have hf : Measurable f := by unfold f; fun_prop
  have hP : 0 ≤ P := by unfold P; positivity
  have hM : 0 ≤ M := by unfold M; have := fourthMoment_nonneg d; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hE₁ : 1 ≤ E := Real.one_le_exp_iff.mpr (sq_nonneg _)
  have hf₀ : (∫⁻ n, f n ∂sourceLaw d 1) ≤ ENNReal.ofReal M := by
    simpa only [f, sub_zero] using lintegral_polynomial h hh (0 : Signal d) (by simpa using hh)
  have hf₁ : (∫⁻ n, f (n - (2 : ℝ) • v) ∂sourceLaw d 1) ≤ ENNReal.ofReal M :=
    lintegral_polynomial h hh _ (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      gcongr)
  have he₀ : (∫⁻ n, f n ∂sourceLaw d 1) ≤ ENNReal.ofReal (M * E) :=
    hf₀.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hM hE₁))
  have he₁ : (∫⁻ n, ENNReal.ofReal (tilt n v ^ 2) * f n ∂sourceLaw d 1) ≤ ENNReal.ofReal (M * E) := by
    rw [lintegral_tilt_sq v hf, mul_comm M E, ENNReal.ofReal_mul hE]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (norm_nonneg _) hv _))) hf₁
  calc
    _ ≤ ∫⁻ n, ENNReal.ofReal (10 * P) * (f n + ENNReal.ofReal (tilt n v ^ 2) * f n) ∂sourceLaw d 1 := by
      refine lintegral_mono fun n => (ENNReal.ofReal_le_ofReal (correction_envelope β h hβ hh u v n hv)).trans_eq ?_
      change ENNReal.ofReal (10 * P * (1 + ‖n‖ + h) ^ 4 * (1 + tilt n v ^ 2)) = _
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ 10 * P),
        ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
      simp only [f]
      ring
    _ ≤ ENNReal.ofReal (10 * P) * (ENNReal.ofReal (M * E) + ENNReal.ofReal (M * E)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hf]
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      change _ = ENNReal.ofReal (gaussianConstant d h * P)
      congr 1
      unfold gaussianConstant M E
      ring

theorem noise_integral_correction_sq (β h : ℝ) (hβ : |1 - β| ≤ 1) (hh : 0 ≤ h)
    (u v : Signal d) (hv : ‖v‖ ≤ h) :
    (∫ n, ‖noiseCorrection β u v n‖ ^ 2 ∂sourceLaw d 1) ≤
      gaussianConstant d h * ((β ^ 2 + ‖u‖ ^ 2) * ‖v‖ ^ 2) := by
  have hle := noise_lintegral_correction_sq β h hβ hh u v hv
  have hi : Integrable (fun n => ‖noiseCorrection β u v n‖ ^ 2) (sourceLaw d 1) :=
    ⟨(show Measurable (fun n => ‖noiseCorrection β u v n‖ ^ 2) by fun_prop).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr
        (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by have := gaussianConstant_nonneg d h; positivity)).mp hle

#print axioms noise_lintegral_correction_sq
#print axioms noise_integral_correction_sq

end Journal.ComparisonBound
