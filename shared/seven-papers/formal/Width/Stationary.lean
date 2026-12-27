import Width.Tightness
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace Width

variable {X N : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X]

/-- A probability limit of tight approximate laws is stationary and exact.
    The hypotheses are convergence of the finite averages of the residual
    and the shift boundary terms, tested before taking the weak limit. -/
theorem stationary_exact_of_approx (μ : N → ProbabilityMeasure X)
    (F : Filter N) [NeBot F] (hc : IsCompact (closure (Set.range μ)))
    (shift : ℤ → X → X) (hs : ∀ t, Continuous (shift t))
    (g : X →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x)
    (hboundary : ∀ (t : ℤ) (f : X →ᵇ ℝ),
      Tendsto (fun j => (∫ x, f (shift t x) ∂(μ j : Measure X)) -
        ∫ x, f x ∂(μ j : Measure X)) F (𝓝 0))
    (hloss : Tendsto (fun j => ∫ x, g x ∂(μ j : Measure X)) F (𝓝 0)) :
    ∃ ν : ProbabilityMeasure X, (∀ t, MeasurePreserving (shift t) ν ν) ∧
      ∀ᵐ x ∂(ν : Measure X), ∀ t : ℤ, g (shift t x) = 0 := by
  obtain ⟨ν,_,hν⟩ := hc.exists_mapClusterPt (u := μ) (f := F)
    (le_principal_iff.mpr (show ∀ᶠ j in Filter.map μ F, j ∈ closure (range μ) from eventually_map.mpr (Eventually.of_forall (fun j => subset_closure (mem_range_self j)))))
  obtain ⟨U,hUF,hU⟩ := mapClusterPt_iff_ultrafilter.mp hν
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU
  have hmeasure (t : ℤ) : MeasurePreserving (shift t) ν ν := by
    have hm : ∀ j, AEMeasurable (shift t) (μ j : Measure X) := fun _ => (hs t).measurable.aemeasurable
    let mv := fun j => (μ j).map (shift t)
    have hmv : Tendsto mv (U : Filter N) (𝓝 ν) := by
      apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      intro f
      have hf := ((hboundary t f).mono_left hUF).add (hlim f)
      simp only [sub_add_cancel, zero_add] at hf
      simpa [mv, ProbabilityMeasure.toMeasure_map, integral_map (hm _) f.continuous.measurable.aestronglyMeasurable] using hf
    have hm' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν hU (hs t)
    have he := tendsto_nhds_unique hm' hmv
    refine ⟨(hs t).measurable, ?_⟩
    simpa [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure he
  have hi : ∫ x, g x ∂(ν : Measure X) = 0 :=
    tendsto_nhds_unique (hlim g) (hloss.mono_left hUF)
  have hzero := (integral_eq_zero_iff_of_nonneg hg (g.integrable (ν : Measure X))).mp hi
  refine ⟨ν,hmeasure,ae_all_iff.mpr (fun t => ?_)⟩
  apply (ae_map_iff (hmeasure t).measurable.aemeasurable (measurableSet_eq_fun g.continuous.measurable measurable_const)).mp
  rw [(hmeasure t).map_eq]
  exact hzero.mono (fun x hx => hx)

end Width



