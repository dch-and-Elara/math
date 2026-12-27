import Network.SourceCoupledZoom
import Network.SourceQuantile

namespace Network.Source
open Filter Set MeasureTheory ProbabilityTheory
open scoped _root_.Topology

private theorem clipUnit_preserving : MeasurePreserving clipUnit (intervalUniform 0 1) (intervalUniform 0 1) := by
  obtain ⟨_,h⟩ := interval_spec (by norm_num : (0:ℝ) < 1)
  have hae : ∀ᵐ x ∂intervalUniform 0 1, x ∈ Icc (0:ℝ) 1 := by
    rw [← h]
    exact Measure.support_mem_ae
  refine ⟨(continuous_const.min (continuous_const.max continuous_id)).measurable,?_⟩
  rw [Measure.map_congr (hae.mono fun _ hx => clipUnit_eq hx)]
  exact Measure.map_id

/-- Conditional zooms with the same law in every context admit a fixed-gain
    transfer controlled by CDF distance from the uniform law. -/
theorem common_conditional_zoom {s n : ℕ} (G : Topology s n)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ν τ : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] [∀ j, IsProbabilityMeasure (τ j)]
    {r δ : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hδ : ∀ j, 0 ≤ δ j) (hlim : Tendsto δ atTop (𝓝 0))
    (hμ : ∀ j, ((τ j).prod (ν j)).map (fun p : ℝ × ℝ => p.1+r j*p.2) = μ)
    (hν : ∀ j, ν j (Icc (0:ℝ) 1)ᶜ = 0)
    (hc : ∀ j t, t ∈ Icc (0:ℝ) 1 → |cdf (ν j) t-t| ≤ δ j) :
    RobustRegion G μ ⊆ RobustRegion G (intervalUniform 0 1) := by
  let _ : IsProbabilityMeasure (intervalUniform 0 1) := (interval_spec (by norm_num : (0:ℝ) < 1)).1
  exact coupled_zoom_region G hr hδ hlim (fun j => select_translate (hμ j))
    (fun j => unitQuantile_preserving (hν j)) clipUnit_preserving
    (fun j => unitQuantile_near (hν j) (hδ j) (hc j))

#print axioms Network.Source.common_conditional_zoom
end Network.Source
