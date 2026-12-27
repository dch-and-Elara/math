import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Independence.Basic

namespace Network

open Set MeasureTheory ProbabilityTheory

/-- Binary relative entropy in the interior of the probability interval. -/
noncomputable def formatBernoulliKL (r s : ℝ) : ℝ :=
  r * Real.log (r / s) + (1 - r) * Real.log ((1 - r) / (1 - s))

theorem format_bernoulli_kl_pos {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hs : s < 1) :
    0 < formatBernoulliKL r s := by
  have hs₀ := hr.trans hrs
  have hr₁ := sub_pos.mpr (hrs.trans hs)
  have hs₁ := sub_pos.mpr hs
  have hleft := Real.log_lt_sub_one_of_pos (div_pos hs₀ hr) ((one_lt_div hr).mpr hrs).ne'
  have hright := Real.log_lt_sub_one_of_pos (div_pos hs₁ hr₁)
    ((div_lt_one hr₁).mpr (sub_lt_sub_left hrs 1)).ne
  have hl := mul_lt_mul_of_pos_left hleft hr
  have hh := mul_lt_mul_of_pos_left hright hr₁
  rw [Real.log_div hs₀.ne' hr.ne'] at hl
  rw [Real.log_div hs₁.ne' hr₁.ne'] at hh
  have h₀ : r * (s / r - 1) = s - r := by field_simp
  have h₁ : (1 - r) * ((1 - s) / (1 - r) - 1) = r - s := by field_simp; ring
  rw [h₀] at hl
  rw [h₁] at hh
  unfold formatBernoulliKL
  rw [Real.log_div hr.ne' hs₀.ne',Real.log_div hr₁.ne' hs₁.ne']
  linarith only [hl,hh]

private theorem bernoulli_tilt {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hs : s < 1) :
    ∃ t : ℝ, t < 0 ∧ Real.log (s * Real.exp t + (1 - s)) - t * r = -formatBernoulliKL r s := by
  let a := r / s
  let b := (1 - r) / (1 - s)
  have hs₀ := hr.trans hrs
  have h₁s : 0 < 1 - s := sub_pos.mpr hs
  have ha : 0 < a := div_pos hr hs₀
  have hb : 0 < b := div_pos (sub_pos.mpr (hrs.trans hs)) h₁s
  have hab : a < b :=
    (div_lt_one hs₀).mpr hrs |>.trans ((one_lt_div h₁s).mpr (sub_lt_sub_left hrs 1))
  let t := Real.log a - Real.log b
  refine ⟨t,sub_neg.mpr (Real.log_lt_log ha hab),?_⟩
  have hm : s * Real.exp t + (1 - s) = b⁻¹ := by
    rw [show Real.exp t = a / b by simp only [t,Real.exp_sub,Real.exp_log ha,Real.exp_log hb]]
    rw [← one_div,eq_div_iff hb.ne']
    calc
      _ = s * a + (1 - s) * b := by field_simp
      _ = 1 := by
        have hsa : s * a = r := by dsimp [a]; field_simp
        have hsb : (1 - s) * b = 1 - r := by dsimp [b]; field_simp
        rw [hsa,hsb]
        ring
  rw [hm,Real.log_inv]
  unfold t formatBernoulliKL a b
  ring

variable {A : Type} [MeasurableSpace A]

/-- The actual iid indicator block has the product Bernoulli law. -/
theorem format_bernoulli_indicator_block_law (μ : Measure A) [IsProbabilityMeasure μ]
    {E : Set A} (hE : MeasurableSet E) (d : ℕ) :
    (Measure.pi (fun _ : Fin d => μ)).map (fun x k => E.indicator (1 : A → ℝ) (x k)) =
      Measure.pi (fun _ : Fin d => bernoulliMeasure (1 : ℝ) 0 ⟨μ.real E, by simp⟩) := by
  have hl := hasLaw_indicator_one_bernoulliMeasure (P := μ) (M := ℝ) hE.nullMeasurableSet
  have : ∀ _ : Fin d, SigmaFinite (μ.map (E.indicator (1 : A → ℝ))) :=
    fun _ => hl.map_eq.symm ▸ inferInstance
  rw [Measure.pi_map_pi (fun _ : Fin d => hl.aemeasurable)]
  simp_rw [hl.map_eq]

/-- Chernoff's lower-tail estimate for the Bernoulli product measure. -/
theorem format_bernoulli_lower_tail (s : Set.Icc (0 : ℝ) 1) (d : ℕ) {r : ℝ}
    (hr : 0 < r) (hrs : r < (s : ℝ)) (hs : (s : ℝ) < 1) :
    (Measure.pi (fun _ : Fin d => bernoulliMeasure (1 : ℝ) 0 s)).real
      {x | ∑ k, x k < r*d} ≤
      Real.exp (-(d : ℝ) * formatBernoulliKL r s) := by
  let B := bernoulliMeasure (1 : ℝ) 0 s
  let ν := Measure.pi (fun _ : Fin d => B)
  let X (k : Fin d) (x : Fin d → ℝ) := x k
  let Y (x : Fin d → ℝ) := ∑ k, X k x
  have hX : ∀ k, Measurable (X k) := measurable_pi_apply
  have hind : iIndepFun X ν := iIndepFun_pi (fun _ => aemeasurable_id)
  obtain ⟨t,ht,hlog⟩ := bernoulli_tilt hr hrs hs
  have hLaw (k : Fin d) : HasLaw (X k) B ν :=
    (measurePreserving_eval (fun _ : Fin d => B) k).hasLaw
  have hi (k : Fin d) : Integrable (fun x => Real.exp (t * X k x)) ν :=
    (hLaw k).integrable_comp (integrable_bernoulliMeasure 1 0 s (fun z => Real.exp (t*z)))
  have hy : Y = ∑ k, X k := by ext x; simp [Y,Finset.sum_apply]
  have hYi : Integrable (fun x => Real.exp (t * Y x)) ν := by
    rw [hy]
    exact hind.integrable_exp_mul_sum hX (fun k _ => hi k)
  have hmgf (k : Fin d) : mgf (X k) ν t = (s : ℝ) * Real.exp t + (1-s) := by
    change (∫ x, ((fun z : ℝ => Real.exp (t * z)) ∘ X k) x ∂ν) = _
    rw [(hLaw k).integral_comp (f := fun z : ℝ => Real.exp (t * z)) (by fun_prop)]
    simp [B,integral_bernoulliMeasure,smul_eq_mul]
  have hcgf : cgf Y ν t = (d : ℝ) * Real.log ((s : ℝ) * Real.exp t + (1-s)) := by
    rw [hy,hind.cgf_sum hX (fun k _ => hi k)]
    simp [cgf,hmgf,nsmul_eq_mul]
  calc
    ν.real {x | Y x < r*d} ≤ ν.real {x | Y x ≤ r*d} :=
      measureReal_mono (fun x (hx : Y x < r*d) => show Y x ≤ r*d from hx.le)
    _ ≤ Real.exp (-t * (r*d) + cgf Y ν t) := measure_le_le_exp_cgf _ ht.le hYi
    _ = Real.exp (-(d : ℝ) * formatBernoulliKL r s) := by
      rw [hcgf,show -t * (r*d) + (d : ℝ) * Real.log ((s : ℝ) * Real.exp t + (1-s)) =
        (d : ℝ) * (Real.log ((s : ℝ) * Real.exp t + (1-s)) - t*r) by ring,hlog]
      rw [mul_neg,neg_mul]

end Network
