import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology

/-- Uniform convergence on the compact graph box lets the test function
    vary along the weakly converging laws. The weak limit may be an
    arbitrary probability measure on that box. -/
theorem format_weak_limit_residual {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X) (hμ : Tendsto μ atTop (𝓝 ν))
    (F : ℕ → X → ℝ) (f : X → ℝ) (hF : ∀ n, Continuous (F n)) (hf : Continuous f)
    (hu : TendstoUniformly F f atTop) (hn : ∀ x, 0 ≤ f x)
    (he : Tendsto (fun n => ∫ x, F n x ∂(μ n : Measure X)) atTop (𝓝 0)) :
    ∀ᵐ x ∂(ν : Measure X), f x = 0 := by
  have hweak := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace hf hμ
  have hfi (ρ : ProbabilityMeasure X) : Integrable f (ρ : Measure X) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFi (n : ℕ) : Integrable (F n) (μ n : Measure X) :=
    (hF n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff : Tendsto (fun n => (∫ x, F n x ∂(μ n : Measure X)) - ∫ x, f x ∂(μ n : Measure X))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hu' := (Metric.tendstoUniformly_iff.mp hu) (ε/2) (half_pos hε)
    filter_upwards [hu'] with n hclose
    rw [Real.dist_eq, sub_zero, ← integral_sub (hFi n) (hfi (μ n)), ← Real.norm_eq_abs]
    have hb : ‖∫ x, F n x - f x ∂(μ n : Measure X)‖ ≤ ε/2 := by
      have hc : ∀ᵐ x ∂(μ n : Measure X), ‖F n x - f x‖ ≤ ε/2 := Eventually.of_forall fun x => by
        rw [← dist_eq_norm, dist_comm]
        exact (hclose x).le
      simpa using norm_integral_le_of_norm_le_const hc
    exact hb.trans_lt (half_lt_self hε)
  have ht := hdiff.add hweak
  simp only [zero_add, sub_add_cancel] at ht
  have hz : ∫ x, f x ∂(ν : Measure X) = 0 := tendsto_nhds_unique ht he
  exact (integral_eq_zero_iff_of_nonneg hn (hfi ν)).mp hz

#print axioms Network.format_weak_limit_residual

end Network
