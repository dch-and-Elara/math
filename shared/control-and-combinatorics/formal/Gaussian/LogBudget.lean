import Gaussian.UniformComparison

namespace Journal.Gaussian
open Filter Threshold
open scoped Topology

set_option maxHeartbeats 400000
/-- The supporting line at exp(-u) also covers the endpoint q = 0. -/
theorem log_budget {q : ℝ} (hq : 0 ≤ q) (u : ℝ) :
    q * Real.log (Real.exp 1 / q) ≤ u * q + Real.exp (-u) := by
  rcases hq.eq_or_lt with rfl | hp
  · simpa using (Real.exp_pos (-u)).le
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-u)) hp)
  rw [Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp] at h ⊢
  have hh := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hh
  linarith only [hh]

/-- Uniform in q. The intercept is negligible on the physical rare-event scale. -/
theorem log_budget_uniform (σ C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ q : ℝ, 0 ≤ q →
      C * t * (q * Real.log (Real.exp 1 / q)) ≤
        K * t * q * observationScale t ^ 2 + δ * (t * rareMassScale σ t) := by
  let D := rareSlope σ ^ 2 / 2 + 1
  have hD : rareSlope σ ^ 2 / 2 < D := by unfold D; linarith
  have hp : 0 < D := by unfold D; positivity
  have hlim := ((exp_ratio_zero hD).comp observationScale_tendsto).const_mul C
  simp only [mul_zero] at hlim
  refine ⟨C * D, by positivity, ?_⟩
  have ht : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ h _ => h⟩
  filter_upwards [ht,observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
    (tendsto_order.mp hlim).2 δ hδ] with t ht hR hlim
  intro q hq
  simp only [Function.comp_apply,← mul_div_assoc] at hlim
  have h := (div_lt_iff₀ (sourceMass_pos σ hR)).mp hlim
  rw [sourceMass_eq] at h
  have hb := mul_le_mul_of_nonneg_left (log_budget hq (D * observationScale t ^ 2))
    (mul_pos hC ht).le
  rw [← neg_mul] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left h.le ht.le]

#print axioms log_budget_uniform
end Journal.Gaussian
