import Coarse.Noise

namespace Journal.Correction

open Journal.Gaussian Journal.Comparison Journal.Coarse MeasureTheory Set

variable {d : ℕ}

set_option maxHeartbeats 700000 in
/-- A bounded sender weight admits a source-tail split uniform in the
policy. Both clipping and the discarded event are instances of this bound. -/
theorem sender_weighted_source_square (d : ℕ) (σ D : ℝ) (hD : 0 ≤ D) :
    ∃ A > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (p : NonSignalingPolicy d) (w : SenderMark d → ℝ)
      (R H : ℝ), Measurable w → (∀ m, 0 ≤ w m) → (∀ m, w m ≤ H) → 0 ≤ H →
      (∫ m, ‖m.1‖ ^ 2 * w m ∂senderLaw σ p) ≤
        A * R ^ 2 * (∫ m, w m ∂senderLaw σ p) + C * H * Real.exp (-D * R ^ 2) := by
  let := sourceLaw_isGaussian d σ
  obtain ⟨ρ,hρ,hi⟩ := ProbabilityTheory.IsGaussian.exists_integrable_exp_sq (sourceLaw d σ)
  let F : Signal d → ℝ := fun x => Real.exp (ρ * ‖x‖ ^ 2)
  let M := ∫ x, F x ∂sourceLaw d σ
  have hI : Integrable F (sourceLaw d σ) := hi
  have hf : Measurable F := by unfold F; fun_prop
  have hm₀ : 0 ≤ M := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨(D + 1) / ρ, by positivity, M / ρ, by positivity, fun p w R H hw hw₀ hwH hH => ?_⟩
  let μ := senderLaw σ p
  let A := (D + 1) / ρ
  let c := H / ρ * Real.exp (-D * R ^ 2)
  have hwm : Integrable w μ := (integrable_const H).mono' hw.aestronglyMeasurable (ae_of_all _ fun m => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hw₀ m)]; exact hwH m)
  have hx : Integrable (fun m : SenderMark d => ‖m.1‖ ^ 2) μ :=
    (sender_memLp_source σ p).integrable_norm_pow (by decide)
  have hweighted : Integrable (fun m => ‖m.1‖ ^ 2 * w m) μ := by
    refine (hx.const_mul H).mono' (by fun_prop) (ae_of_all _ fun m => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw₀ m)), mul_comm H]
    exact mul_le_mul_of_nonneg_left (hwH m) (sq_nonneg _)
  have hF : Integrable (fun m : SenderMark d => F m.1) μ := by
    rw [← senderLaw_map_source σ p] at hI
    exact (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).1 hI
  have hM : (∫ m : SenderMark d, F m.1 ∂μ) = M := by
    unfold M
    rw [← senderLaw_map_source σ p, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  have hp (m : SenderMark d) : ‖m.1‖ ^ 2 * w m ≤ A * R ^ 2 * w m + c * F m.1 := by
    have hsplit : ‖m.1‖ ^ 2 ≤ A * R ^ 2 + (Real.exp (-D * R ^ 2) * F m.1) / ρ := by
      have h := Real.add_one_le_exp (-D * R ^ 2 + ρ * ‖m.1‖ ^ 2)
      rw [Real.exp_add] at h
      unfold A F
      rw [show (D + 1) / ρ * R ^ 2 = ((D + 1) * R ^ 2) / ρ by ring,
        ← add_div, le_div_iff₀ hρ]
      linarith only [h, sq_nonneg R]
    have h := mul_le_mul_of_nonneg_right hsplit (hw₀ m)
    have h' := mul_le_mul_of_nonneg_left (hwH m)
      (show 0 ≤ Real.exp (-D * R ^ 2) * F m.1 / ρ by unfold F; positivity)
    calc
      _ ≤ (A * R ^ 2 + Real.exp (-D * R ^ 2) * F m.1 / ρ) * w m := h
      _ = A * R ^ 2 * w m + (Real.exp (-D * R ^ 2) * F m.1 / ρ) * w m := add_mul _ _ _
      _ ≤ A * R ^ 2 * w m + (Real.exp (-D * R ^ 2) * F m.1 / ρ) * H := add_le_add le_rfl h'
      _ = _ := by unfold c; ring
  have he := integral_mono hweighted ((hwm.const_mul (A * R ^ 2)).add (hF.const_mul c)) hp
  simp only [Pi.add_apply] at he
  rw [integral_add (hwm.const_mul (A * R ^ 2)) (hF.const_mul c), integral_const_mul,
    integral_const_mul, hM] at he
  convert he using 1
  unfold c
  ring

#print axioms sender_weighted_source_square

end Journal.Correction
