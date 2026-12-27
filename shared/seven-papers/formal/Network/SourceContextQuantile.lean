import Network.SourceContextFreeze

namespace Network.Source
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal _root_.Topology

variable {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z] [Countable Z]
  {ρ : Measure Z} [IsProbabilityMeasure ρ] {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Real conditional laws on unit parent cells. Their affine mixture must be the
    original scalar law. The condition is on measures, with no code in its statement. -/
theorem context_quantile {ν : Z → Measure ℝ} [∀ z, IsProbabilityMeasure (ν z)]
    (hs : ∀ z, ν z (Icc (0:ℝ) 1)ᶜ = 0) (a : Z → ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (good : Set Z) (hc : ∀ z ∈ good, ∀ t ∈ Icc (0:ℝ) 1, |cdf (ν z) t-t| ≤ ε)
    (hμ : ∀ A : Set ℝ, MeasurableSet A → μ A = ∫⁻ z, (ν z) ((fun u => a z+r*u) ⁻¹' A) ∂ρ) :
    ∃ C : ContextZoom (ρ.prod (intervalUniform 0 1)) (intervalUniform 0 1) μ r ε,
      (ρ.prod (intervalUniform 0 1)) C.goodᶜ = ρ goodᶜ := by
  classical
  let U := intervalUniform 0 1
  let _ : IsProbabilityMeasure U := (interval_spec (by norm_num : (0:ℝ) < 1)).1
  let F (p : Z × ℝ) := a p.1 + r*unitQuantile (ν p.1) p.2
  have hF : Measurable F := by
    intro B hB
    let T (z : Z) := (fun u => a z+r*unitQuantile (ν z) u) ⁻¹' B
    have hT (z : Z) : MeasurableSet (T z) :=
      (measurable_const.add ((unitQuantile_measurable (hs z)).const_mul r)) hB
    have he : F ⁻¹' B = ⋃ z : Z, ({z} : Set Z) ×ˢ T z := by
      ext ⟨z,u⟩
      simp [F,T]
    rw [he]
    exact MeasurableSet.iUnion fun z => (measurableSet_singleton z).prod (hT z)
  have hm : MeasurePreserving F (ρ.prod U) μ := ⟨hF,by
    ext A hA
    rw [Measure.map_apply hF hA,Measure.prod_apply (hF hA),hμ A hA]
    apply lintegral_congr
    intro z
    let B := (fun u : ℝ => a z+r*u) ⁻¹' A
    have hB : MeasurableSet B := (measurable_const.add (measurable_id.const_mul r)) hA
    change U (unitQuantile (ν z) ⁻¹' B) = ν z B
    exact (unitQuantile_preserving (hs z)).measure_preimage hB.nullMeasurableSet⟩
  have hU : ∀ᵐ u ∂U, u ∈ Icc (0:ℝ) 1 := by
    rw [← (interval_spec (by norm_num : (0:ℝ) < 1)).2]
    exact Measure.support_mem_ae
  have hq (z : Z) (hz : z ∈ good) : ∀ᵐ u ∂U, dist (r⁻¹*(F (z,u)-a z)) u ≤ ε := by
    filter_upwards [hU] with u hu
    have he : r⁻¹*(F (z,u)-a z) = unitQuantile (ν z) u := by
      dsimp [F]
      rw [add_comm (a z),add_sub_cancel_right,← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
    rw [he]
    simpa only [clipUnit_eq hu] using unitQuantile_near (hs z) hε (hc z hz) u
  exact ⟨freeze_context good (Set.to_countable _ |>.measurableSet) hm hq,
    freeze_context_bad _ _ _ _⟩

#print axioms Network.Source.context_quantile
end Network.Source
