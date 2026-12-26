import Threshold.ScalarLimit

namespace Journal.Gaussian.Threshold

open Filter
open scoped Topology

private theorem size_limit_of_positive_effort {ι : Type*} {l : Filter ι} {R x z : ι → ℝ} {A η : ℝ}
    (hA : 0 < A) (hη : 0 < η) (hR : Tendsto R l atTop)
    (hx : ∀ r > 0, ∀ᶠ n in l, x n / R n ^ 2 < r)
    (hz : Tendsto (fun n => z n / R n ^ 2) l (𝓝 0))
    (he : ∀ᶠ n in l, η ≤ A * Real.exp (x n) * scalarSize (x n) (z n)) :
    Tendsto (fun n => scalarSize (x n) (z n) / R n ^ 2) l (𝓝 0) := by
  have hzabs : Tendsto (fun n => |z n| / R n ^ 2) l (𝓝 0) := by
    simpa only [abs_div, abs_pow, sq_abs, abs_zero] using hz.abs
  have hz1 : ∀ᶠ n in l, |z n| ≤ R n ^ 2 := by
    filter_upwards [(tendsto_order.mp hzabs).2 1 zero_lt_one, hR.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hr
    simpa using ((div_lt_iff₀ (sq_pos_of_pos hr)).mp hn).le
  have hxabs : Tendsto (fun n => |x n| / R n ^ 2) l (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun r hr => Eventually.of_forall fun n => hr.trans_le (by positivity), ?_⟩
    intro r hr
    filter_upwards [he, hR.eventually (tinyMass_uniform hA hη hr), hx r hr, hz1,
      hR.eventually (eventually_gt_atTop (0 : ℝ))] with n he' ht hu hz' hR'
    have hp := sq_pos_of_pos hR'
    apply (div_lt_iff₀ hp).mpr
    apply abs_lt.mpr
    exact ⟨lt_of_not_ge fun h => (not_lt_of_ge he') (ht _ _ h hz'), (div_lt_iff₀ hp).mp hu⟩
  have hRinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hR
  have hconst : Tendsto (fun n => (1 : ℝ) / R n ^ 2) l (𝓝 0) := by
    simpa only [one_div, ← inv_pow, Function.comp_def, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hRinv.pow 2
  simpa only [scalarSize, add_div, zero_add] using (hconst.add hxabs).add hzabs

theorem positiveGain_compact {ι : Type*} {l : Filter ι}
    {R x z w : ι → ℝ} {σ ε η ω : ℝ} (hσ : 1 / 2 < σ) (hε : 0 < ε) (hη : 0 < η) (hω : 0 < ω)
    (hR : Tendsto R l atTop)
    (hx : ∀ r > 0, ∀ᶠ n in l, x n / R n ^ 2 < r)
    (hz : Tendsto (fun n => z n / R n ^ 2) l (𝓝 0)) (hw : Tendsto w l (𝓝 ω))
    (hnet : ∀ᶠ n in l, η ≤ finiteGain σ ε (R n) (Real.exp (x n)) (z n) (w n)) :
    ∃ T : ℝ, ∀ᶠ n in l, scalarSize (x n) (z n) ≤ T := by
  let b := rareSlope σ
  let a := signalRadius σ
  let C := effortCoefficient σ
  let θ := crossoverPower σ
  let d := C * (1 - Real.log b)
  let bR := fun n => sourceLevel σ (R n) / R n
  let CR := fun n => 2 * σ / bR n
  let dR := fun n => CR n * (1 - Real.log (bR n))
  let pR := fun n => height σ (R n) (z n) / R n
  let E := fun n => finiteEffort σ (R n) (Real.exp (x n)) (z n)
  let J := fun n => w n * a ^ 2 * windowOverlap σ ε (R n) (Real.exp (x n)) (z n)
  let L := fun n => scalarSize (x n) (z n)
  let M := |d| + |C| + |a| + 3
  let A := M * (M + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have ha : 2 < a := signalRadius_gt_two hσ
  have hb : 0 < b := rareSlope_pos hσ
  have hθ : 0 < θ := (crossoverPower_range hσ).1
  have hC : 0 < C := effortCoefficient_pos hσ
  have hηC : 0 < θ * (C + 1) - 1 := by
    have h := penaltyExponent_pos hσ
    change 0 < θ * C - (1 - θ) at h
    nlinarith only [h]
  have hbR : Tendsto bR l (𝓝 b) := (sourceLevel_div_tendsto σ).comp hR
  have hCR : Tendsto CR l (𝓝 C) := tendsto_const_nhds.div hbR hb.ne'
  have hdR : Tendsto dR l (𝓝 d) := hCR.mul (tendsto_const_nhds.sub (hbR.log hb.ne') (a := 1))
  have hpR : Tendsto pR l (𝓝 a) := height_div_tendsto σ hR hz
  have hdM : |d| < M := by dsimp [M]; linarith [abs_nonneg C, abs_nonneg a]
  have hCM : |C| < M := by dsimp [M]; linarith [abs_nonneg d, abs_nonneg a]
  have haM : a < M := by dsimp [M]; linarith [abs_nonneg d, abs_nonneg C, le_abs_self a]
  have hcoarse : ∀ᶠ n in l, E n ≤ A * Real.exp (x n) * L n := by
    filter_upwards [(tendsto_order.mp hbR).1 0 hb, (tendsto_order.mp hdR.abs).2 M hdM,
      (tendsto_order.mp hCR.abs).2 M hCM, (tendsto_order.mp hpR).1 0 (by linarith),
      (tendsto_order.mp hpR).2 M haM] with n hbn hd'n hCn hp₀ hpM
    have hxL : |x n| ≤ L n := by dsimp [L, scalarSize]; linarith [abs_nonneg (z n)]
    have hzL : |z n| ≤ L n := by dsimp [L, scalarSize]; linarith [abs_nonneg (x n)]
    have hL1 := scalarSize_ge_one (x n) (z n)
    have hLin : dR n - CR n * x n - z n ≤ (M + 1) * L n := by
      have h₁ := mul_le_mul_of_nonneg_right hCn.le (abs_nonneg (x n))
      have h₂ := le_abs_self (-(CR n * x n))
      rw [abs_neg, abs_mul] at h₂
      have h₃ := mul_le_mul_of_nonneg_left (show |x n| + 1 ≤ L n by dsimp [L, scalarSize]; linarith [abs_nonneg (z n)]) hM.le
      nlinarith only [h₁, h₂, h₃, le_abs_self (dR n), hd'n, neg_le_abs (z n), hzL]
    change finiteEffort σ (R n) (Real.exp (x n)) (z n) ≤ _
    rw [finiteEffort_exp_eq hbn]
    change pR n * Real.exp (x n) * (dR n - CR n * x n - z n) ≤ _
    calc
      _ ≤ pR n * Real.exp (x n) * ((M + 1) * L n) :=
        mul_le_mul_of_nonneg_left hLin (mul_pos hp₀ (Real.exp_pos _)).le
      _ ≤ M * Real.exp (x n) * ((M + 1) * L n) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpM.le (Real.exp_pos _).le)
        exact mul_nonneg (by linarith) (by linarith)
      _ = _ := by dsimp [A]; ring
  have hwpos := (tendsto_order.mp hw).1 (ω / 2) (by linarith)
  have hEpos : ∀ᶠ n in l, η ≤ E n := by
    filter_upwards [hnet, hwpos, hR.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hwn hRn
    have hj : 0 ≤ J n := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg a))
      (windowOverlap_nonneg hσ hRn (Real.exp_pos _).le)
    change η ≤ E n - J n at hn
    linarith only [hn, hj]
  have hLsmall := size_limit_of_positive_effort hA hη hR hx hz
    ((hEpos.and hcoarse).mono fun _ h => h.1.trans h.2)
  obtain ⟨W, hW, hWpos⟩ := exists_positive_truncation hσ
  let D := ω / 2 * a ^ 2 * Real.exp (θ * Real.log (phi 0)) * truncatedKernel σ W
  have hD : 0 < D := mul_pos (mul_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith))) (Real.exp_pos _)) hWpos
  obtain ⟨δ, hδ, T, hT⟩ := escape_compact hC.le hθ hηC hA hD hη M hM.le
  have hCerr : ∀ᶠ n in l, |CR n - C| < δ := by
    have h := (hCR.sub_const C).abs
    rw [sub_self, abs_zero] at h
    exact (tendsto_order.mp h).2 δ hδ
  have hpot : ∀ᶠ n in l, C * x n + z n ≤ M + δ * L n := by
    filter_upwards [hEpos, (tendsto_order.mp hbR).1 0 hb, (tendsto_order.mp hdR.abs).2 M hdM,
      (tendsto_order.mp hpR).1 0 (by linarith), hCerr] with n hEn hbn hdn hpn hCn
    have hbr : 0 < dR n - CR n * x n - z n := by
      have h := hη.trans_le hEn
      change 0 < finiteEffort σ (R n) (Real.exp (x n)) (z n) at h
      rw [finiteEffort_exp_eq hbn] at h
      exact pos_of_mul_pos_right h (mul_pos hpn (Real.exp_pos _)).le
    have hxL : |x n| ≤ L n := by dsimp [L, scalarSize]; linarith [abs_nonneg (z n)]
    have hdiff : (C - CR n) * x n ≤ δ * L n := by
      calc
        _ ≤ |(C - CR n) * x n| := le_abs_self _
        _ = |CR n - C| * |x n| := by rw [abs_mul, abs_sub_comm]
        _ ≤ δ * L n := mul_le_mul hCn.le hxL (abs_nonneg _) hδ.le
    nlinarith only [hbr, hdiff, le_abs_self (dR n), hdn]
  have hpen : ∀ᶠ n in l, D * Real.exp (θ * (x n - z n) - δ * L n) ≤ J n := by
    filter_upwards [hwpos, hR.eventually (eventually_gt_atTop (0 : ℝ)),
      center_window_eventually hσ hε hW.le hR hLsmall,
      remainderBound_le_linear_eventually σ W hR hLsmall hδ] with n hwn hRn hwin hrem
    have hp := windowOverlap_center_lower hσ hRn hW.le hwin (δ := δ * L n) (fun y hy => by
      have he := crossover_errors_le hσ hW.le hRn (x n) (z n) hy
      exact ⟨(neg_le_neg hrem).trans he.1, (neg_le_neg hrem).trans he.2⟩)
    have hb' := windowOverlap_nonneg hσ hRn (m := Real.exp (x n)) (ε := ε) (z := z n) (Real.exp_pos _).le
    calc
      _ = (ω / 2 * a ^ 2) * (Real.exp (-(δ * L n)) * crossoverAmplitude σ (x n) (z n) * truncatedKernel σ W) := by
        dsimp only [D, crossoverAmplitude, θ]
        rw [show crossoverPower σ * (x n + Real.log (phi 0) - z n) =
          crossoverPower σ * Real.log (phi 0) + crossoverPower σ * (x n - z n) by ring, Real.exp_add,
          show crossoverPower σ * (x n - z n) - δ * L n =
            -(δ * L n) + crossoverPower σ * (x n - z n) by ring, Real.exp_add]
        ring
      _ ≤ (ω / 2 * a ^ 2) * windowOverlap σ ε (R n) (Real.exp (x n)) (z n) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg (by linarith) (sq_nonneg a))
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwn.le (sq_nonneg a)) hb'
  refine ⟨T, ?_⟩
  filter_upwards [hpot, hcoarse, hpen, hnet] with n hpn hEn hJn hn
  exact hT (x n) (z n) (E n) (J n) hpn hEn hJn hn

end Journal.Gaussian.Threshold
