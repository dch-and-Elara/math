import Coarse.Discarded

namespace Journal.Coarse

open Journal.Gaussian Journal.Comparison MeasureTheory
open scoped ENNReal

variable {d : ℕ}

theorem actual_map_source (σ : ℝ) (p : NonSignalingPolicy d) :
    (actualLaw σ p).map (fun s => s.1.1) = sourceLaw d σ := by
  rw [← law_actual σ p, show (fun s : Transcript d => s.1.1) = Prod.fst ∘ senderMark from rfl,
    ← Measure.map_map measurable_fst measurable_senderMark, law_map_senderMark σ p measurable_snd,
    senderLaw_map_source σ p]

set_option maxHeartbeats 650000 in
/-- A Gaussian second moment on an arbitrary transcript event is controlled
by its probability. The event may depend on both marks. -/
theorem actual_source_square_event_log (d : ℕ) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ (p : NonSignalingPolicy d) (D : Set (Transcript d)),
      let q := (actualLaw σ p).real D
      (∫ s in D, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) ≤ C * (q * Real.log (Real.exp 1 / q)) := by
  let := sourceLaw_isGaussian d σ
  obtain ⟨ρ,hρ,hi⟩ := ProbabilityTheory.IsGaussian.exists_integrable_exp_sq (sourceLaw d σ)
  let H : Signal d → ℝ := fun x => Real.exp (ρ * ‖x‖ ^ 2)
  let M := ∫ x, H x ∂sourceLaw d σ
  have hI : Integrable H (sourceLaw d σ) := hi
  have hHm : Measurable H := by unfold H; fun_prop
  have hM : 0 ≤ M := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨(1 + M) / ρ, by positivity, fun p D => ?_⟩
  let μ := actualLaw σ p
  let q := μ.real D
  change (∫ s in D, ‖s.1.1‖ ^ 2 ∂μ) ≤ (1 + M) / ρ * (q * Real.log (Real.exp 1 / q))
  by_cases hq₀ : q = 0
  · have hzero : μ.restrict D = 0 := Measure.restrict_eq_zero.2
      ((measureReal_eq_zero_iff (μ := μ) (s := D) (measure_ne_top _ _)).mp hq₀)
    rw [hzero, integral_zero_measure, hq₀, zero_mul, mul_zero]
  have hqp : 0 < q := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq₀)
  have hql : q ≤ 1 := measureReal_le_one
  have hlog : Real.log q ≤ 0 := Real.log_nonpos hqp.le hql
  have hx : Integrable (fun s : Transcript d => ‖s.1.1‖ ^ 2) μ :=
    (actual_memLp_source σ p).integrable_norm_pow (by decide)
  have hmap : μ.map (fun s => s.1.1) = sourceLaw d σ := actual_map_source σ p
  have hmeas : Measurable (fun s : Transcript d => s.1.1) := by fun_prop
  have hH : Integrable (fun s => H s.1.1) μ := by
    rw [← hmap] at hI
    exact (integrable_map_measure hHm.aestronglyMeasurable hmeas.aemeasurable).1 hI
  have hHM : (∫ s, H s.1.1 ∂μ) = M := by
    unfold M
    rw [← hmap, integral_map hmeas.aemeasurable hHm.aestronglyMeasurable]
  have hp (s : Transcript d) : ρ * ‖s.1.1‖ ^ 2 ≤ -Real.log q + q * H s.1.1 := by
    have he := Real.add_one_le_exp (Real.log q + ρ * ‖s.1.1‖ ^ 2)
    rw [Real.exp_add, Real.exp_log hqp] at he
    change _ ≤ -Real.log q + q * Real.exp (ρ * ‖s.1.1‖ ^ 2)
    linarith only [he]
  have hConst : Integrable (fun _ : Transcript d => -Real.log q) (μ.restrict D) := integrable_const _
  have hInt := integral_mono (hx.const_mul ρ).restrict
    (hConst.add (hH.const_mul q).restrict) hp
  simp only [Pi.add_apply] at hInt
  rw [integral_const_mul, integral_add hConst (hH.const_mul q).restrict,
    integral_const, integral_const_mul, measureReal_restrict_apply_univ, smul_eq_mul] at hInt
  have htail : (∫ s in D, H s.1.1 ∂μ) ≤ M := by
    rw [← hHM]
    exact setIntegral_le_integral hH (ae_of_all _ fun _ => (Real.exp_pos _).le)
  have hle : ρ * (∫ s in D, ‖s.1.1‖ ^ 2 ∂μ) ≤ (1 + M) * (q * (1 - Real.log q)) := by
    have he := mul_le_mul_of_nonneg_left htail hqp.le
    have hlog' : 0 ≤ -Real.log q := neg_nonneg.mpr hlog
    have h₁ : 0 ≤ q * (1 + M * (-Real.log q)) := by positivity
    change ρ * (∫ s in D, ‖s.1.1‖ ^ 2 ∂μ) ≤ (1 + M) * (q * (1 - Real.log q))
    change ρ * (∫ s in D, ‖s.1.1‖ ^ 2 ∂μ) ≤ q * (-Real.log q) + q * (∫ s in D, H s.1.1 ∂μ) at hInt
    linarith only [hInt, he, h₁]
  rw [Real.log_div (Real.exp_ne_zero _) hq₀, Real.log_exp]
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  simpa only [mul_comm ρ] using hle

#print axioms actual_source_square_event_log

end Journal.Coarse
