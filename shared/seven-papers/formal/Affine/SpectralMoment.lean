import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Topology
open Finset Matrix MeasureTheory Set Filter

namespace Affine.Spectral

set_option linter.unusedSectionVars false

variable {β : Type*} [Fintype β] (deg : β → ℕ)

noncomputable def noise (ρ : ℝ) (f : β → ℝ) : ℝ :=
  ∑ S, ρ ^ deg S * f S

noncomputable def moment (α : ℝ) (f : β → ℝ) : ℝ :=
  ∑ S, (deg S : ℝ) ^ α * f S

noncomputable def resolventMass (t : ℝ) (f : β → ℝ) : ℝ :=
  ∑ S, (t + (deg S))⁻¹ * f S

private theorem intervalIntegrable_weighted_term (t : ℝ) (ht : 0 < t) (d : ℕ) (w : ℝ) :
    IntervalIntegrable (fun r : ℝ => r ^ (t + d - 1) * w) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) d] : -1 < t + (d : ℝ) - 1)).mul_const w

private theorem resolvent_integral (t : ℝ) (ht : 0 < t) (f : β → ℝ) :
    (∫ r in (0 : ℝ)..1, r ^ (t - 1) * noise deg r f) = resolventMass deg t f := by
  let p (S : β) (r : ℝ) := r ^ (t + (deg S) - 1) * f S
  have he (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      r ^ (t - 1) * noise deg r f = ∑ S, p S r := by
    unfold noise
    rw [mul_sum]
    apply sum_congr rfl
    intro S _
    rw [← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_add hr.1]
    congr 2
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one he]
  rw [intervalIntegral.integral_finsetSum (fun S _ =>
    intervalIntegrable_weighted_term t ht (deg S) (f S))]
  unfold resolventMass
  apply sum_congr rfl
  intro S _
  have hpos : 0 < t + ((deg S) : ℝ) := by positivity
  simp only [intervalIntegral.integral_mul_const]
  rw [integral_rpow (Or.inl (by linarith : -1 < t + ((deg S) : ℝ) - 1))]
  simp [Real.zero_rpow hpos.ne', sub_add_cancel, one_div]

private theorem integrable_noise_weight (t : ℝ) (ht : 0 < t) (f : β → ℝ) :
    IntervalIntegrable (fun r : ℝ => r ^ (t - 1) * noise deg r f) volume 0 1 := by
  apply (IntervalIntegrable.sum univ (fun S _ =>
    intervalIntegrable_weighted_term t ht (deg S) (f S))).congr_uIoo
  intro r hr
  rw [uIoo_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hr
  have hr' : 0 < r := hr.1
  simp only [Finset.sum_apply]
  symm
  unfold noise
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  rw [← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_add hr']
  congr 2
  ring

private theorem rpowIntegrandMass_eq (p t : ℝ) (f : β → ℝ) :
    (∑ S, Real.rpowIntegrand₀₁ p t ((deg S) : ℝ) * f S) =
      t ^ p * (t⁻¹ * (∑ S, f S) - resolventMass deg t f) := by
  unfold resolventMass
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro S _
  unfold Real.rpowIntegrand₀₁
  ring

private theorem moment_eq_integral (p : ℝ) (μ : Measure ℝ)
    (hμ : ∀ x ∈ Ici (0 : ℝ), IntegrableOn (fun t => Real.rpowIntegrand₀₁ p t x) (Ioi 0) μ ∧
      x ^ p = ∫ t in Ioi 0, Real.rpowIntegrand₀₁ p t x ∂μ)
    (f : β → ℝ) :
    moment deg p f = ∫ t in Ioi (0 : ℝ), ∑ S, Real.rpowIntegrand₀₁ p t ((deg S) : ℝ) *
      f S ∂μ := by
  unfold moment
  rw [integral_finsetSum univ (fun S _ => ((hμ (deg S) (show (0 : ℝ) ≤ ((deg S) : ℝ) by positivity)).1).mul_const _)]
  apply sum_congr rfl
  intro S _
  rw [(hμ (deg S) (show (0 : ℝ) ≤ ((deg S) : ℝ) by positivity)).2, integral_mul_const]

private theorem interior_moment_of_noise {f g : β → ℝ}
    (he : (∑ S, f S) = ∑ S, g S)
    (hn : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → noise deg ρ g ≤ noise deg ρ f)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : moment deg p f ≤ moment deg p g := by
  obtain ⟨μ, hμ⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hp
  rw [moment_eq_integral deg p μ hμ, moment_eq_integral deg p μ hμ]
  apply setIntegral_mono_on
  · unfold IntegrableOn
    convert integrable_finsetSum' univ
      (fun (S : β) _ => (hμ (deg S) (show (0 : ℝ) ≤ ((deg S) : ℝ) by positivity)).1.mul_const (f S)) using 1
    funext t
    simp only [Finset.sum_apply]
  · unfold IntegrableOn
    convert integrable_finsetSum' univ
      (fun (S : β) _ => (hμ (deg S) (show (0 : ℝ) ≤ ((deg S) : ℝ) by positivity)).1.mul_const (g S)) using 1
    funext t
    simp only [Finset.sum_apply]
  · exact measurableSet_Ioi
  · intro t ht
    have ht' : 0 < t := ht
    have hr : resolventMass deg t g ≤ resolventMass deg t f := by
      rw [← resolvent_integral deg t ht', ← resolvent_integral deg t ht']
      exact intervalIntegral.integral_mono_on (by norm_num) (integrable_noise_weight deg t ht' g)
        (integrable_noise_weight deg t ht' f) (fun ρ hρ =>
          mul_le_mul_of_nonneg_left (hn ρ hρ.1 hρ.2) (Real.rpow_nonneg hρ.1 _))
    rw [rpowIntegrandMass_eq, rpowIntegrandMass_eq, he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hr _) (Real.rpow_nonneg ht'.le _)

theorem moment_continuousAt_one (f : β → ℝ) :
    ContinuousAt (fun p : ℝ => moment deg p f) 1 := by
  unfold moment
  classical
  generalize (univ : Finset β) = U
  induction U using Finset.induction_on with
  | empty => simpa using (continuousAt_const (y := (0 : ℝ)) (x := (1 : ℝ)))
  | @insert S U hS ih =>
      simp only [Finset.sum_insert hS]
      exact (Real.continuousAt_const_rpow' (one_ne_zero : (1 : ℝ) ≠ 0)).mul
        continuousAt_const |>.add ih

theorem moments_of_noise {f g : β → ℝ}
    (he : (∑ S, f S) = ∑ S, g S)
    (hn : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → noise deg ρ g ≤ noise deg ρ f)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) : moment deg p f ≤ moment deg p g := by
  rcases lt_or_eq_of_le hp₁ with hp | rfl
  · exact interior_moment_of_noise deg he hn ⟨hp₀, hp⟩
  · have ht (h : β → ℝ) : Tendsto (fun p => moment deg p h) (𝓝[<] (1 : ℝ))
        (𝓝 (moment deg 1 h)) := (moment_continuousAt_one deg h).continuousWithinAt
    apply le_of_tendsto_of_tendsto (ht f) (ht g)
    filter_upwards [eventually_mem_nhdsWithin (s := Iio (1 : ℝ)) (a := 1),
      (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with p hp₁ hp₀
    exact interior_moment_of_noise deg he hn ⟨hp₀, hp₁⟩


#print axioms moments_of_noise
end Affine.Spectral

