import Gaussian.QuantumValueFinite

namespace Journal.AllPolicies

open Journal.Gaussian MeasureTheory
open scoped ENNReal

private theorem norm_sq_le_two_mul {d : ℕ} (u x : Signal d) :
    ‖u‖ ^ 2 ≤ 2 * (‖u - x‖ ^ 2 + ‖x‖ ^ 2) := by
  calc
    _ ≤ (‖u - x‖ + ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add u x) 2
    _ ≤ _ := by nlinarith [sq_nonneg (‖u - x‖ - ‖x‖)]

/-- The action second moments are controlled pointwise by the squared source
and the physical cost integrand at a positive tariff. -/
theorem action_sq_le_source_add_cost {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x u v : Signal d) :
    ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ (6 + 6 / t) *
      (‖x‖ ^ 2 + (t * ‖u - x‖ ^ 2 + ‖u - v‖ ^ 2)) := by
  have hu := norm_sq_le_two_mul u x
  have hv : ‖v‖ ^ 2 ≤ 2 * (‖u - v‖ ^ 2 + ‖u‖ ^ 2) := by
    simpa only [norm_sub_rev v u] using norm_sq_le_two_mul v u
  have hC : 6 ≤ 6 + 6 / t := le_add_of_nonneg_right (div_nonneg (by norm_num) ht.le)
  have hCt : 6 ≤ (6 + 6 / t) * t := by
    rw [add_mul, div_mul_cancel₀ _ ht.ne']
    linarith
  calc
    _ ≤ 6 * ‖x‖ ^ 2 + 6 * ‖u - x‖ ^ 2 + 2 * ‖u - v‖ ^ 2 := by linarith only [hu, hv]
    _ ≤ (6 + 6 / t) * ‖x‖ ^ 2 + ((6 + 6 / t) * t) * ‖u - x‖ ^ 2 +
        (6 + 6 / t) * ‖u - v‖ ^ 2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hCt (sq_nonneg _)))
        (mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 6).trans hC) (sq_nonneg _))
    _ = _ := by ring

/-- Finite cost at a strictly positive tariff forces both action moments to
be finite under the actual Gaussian law, for any nonsignaling policy. -/
theorem finiteActionMoments_of_policyCost_lt_top {d : ℕ} {σ t : ℝ}
    (p : NonSignalingPolicy d) (ht : 0 < t) (hcost : policyCost σ t p < ⊤) :
    FiniteActionMoments σ p := by
  let μ := actualLaw σ p
  let X (q : Transcript d) := ENNReal.ofReal (‖q.1.1‖ ^ 2)
  let L (q : Transcript d) := ENNReal.ofReal t * ENNReal.ofReal (‖q.2.1 - q.1.1‖ ^ 2) +
    ENNReal.ofReal (‖q.2.1 - q.2.2‖ ^ 2)
  let C := ENNReal.ofReal (6 + 6 / t)
  have hX : Measurable X := by unfold X; fun_prop
  have hL : Measurable L := by unfold L; fun_prop
  have hXfin : (∫⁻ q, X q ∂μ) < ⊤ := by
    unfold X μ
    rw [actualLaw_source_secondMoment]
    exact source_secondMoment_finite d σ
  have hpoint (q : Transcript d) :
      ENNReal.ofReal (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) ≤ C * (X q + L q) := by
    refine (ENNReal.ofReal_le_ofReal (action_sq_le_source_add_cost ht q.1.1 q.2.1 q.2.2)).trans_eq ?_
    unfold C X L
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 6 + 6 / t),
      ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ENNReal.ofReal_add (by positivity : 0 ≤ t * ‖q.2.1 - q.1.1‖ ^ 2) (sq_nonneg _),
      ENNReal.ofReal_mul ht.le]
  have hXL : Measurable (fun q => X q + L q) := hX.add hL
  have hfin : (∫⁻ q, C * (X q + L q) ∂μ) < ⊤ := by
    rw [lintegral_const_mul C hXL, lintegral_add_left hX]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hXfin, hcost⟩)
  exact (lintegral_mono hpoint).trans_lt hfin

theorem policyCost_lt_top_iff_finiteActionMoments {d : ℕ} {σ t : ℝ}
    (p : NonSignalingPolicy d) (ht : 0 < t) :
    policyCost σ t p < ⊤ ↔ FiniteActionMoments σ p :=
  ⟨finiteActionMoments_of_policyCost_lt_top p ht, policyCost_finite_of_moments⟩

#print axioms action_sq_le_source_add_cost
#print axioms finiteActionMoments_of_policyCost_lt_top
#print axioms policyCost_lt_top_iff_finiteActionMoments

end Journal.AllPolicies
