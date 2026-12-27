import Network.SourceContextRegion
import Network.SourceQuantile

namespace Network.Source
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal _root_.Topology

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
  {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Sample the discarded values with a second seed. The augmented context is
    then frozen before feeding the new source into the reduced diagram. -/
noncomputable def freeze_context {r ε : ℝ} (good : Set Z) (hg : MeasurableSet good)
    {base : Z → ℝ} {draw : Z × ℝ → ℝ}
    (hd : MeasurePreserving draw (ρ.prod ν) μ)
    (hnear : ∀ z ∈ good, ∀ᵐ u ∂ν, dist (r⁻¹*(draw (z,u)-base z)) u ≤ ε) :
    ContextZoom (ρ.prod ν) ν μ r ε := by
  classical
  let C : Set (Z × ℝ) := Prod.fst ⁻¹' good
  let F (p : (Z × ℝ) × ℝ) := if p.1.1 ∈ good then draw (p.1.1,p.2) else draw p.1
  have hC : MeasurableSet C := measurable_fst hg
  have hF : Measurable F :=
    (hd.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).piecewise
      (measurable_fst hC) (hd.measurable.comp measurable_fst)
  refine ⟨C,hC,fun z => if z.1 ∈ good then base z.1 else draw z,F,⟨hF,?_⟩,?_,?_⟩
  · ext A hA
    rw [← hd.map_eq,Measure.map_apply hF hA,Measure.map_apply hd.measurable hA,
      ← lintegral_indicator_one (hF hA),← lintegral_indicator_one (hd.measurable hA)]
    let g (p : Z × ℝ) := (draw ⁻¹' A).indicator (1 : Z × ℝ → ℝ≥0∞) p
    let l (z : Z) := ∫⁻ u, g (z,u) ∂ν
    have hm : Measurable g := measurable_const.indicator (hd.measurable hA)
    have hJ : Measurable ((F ⁻¹' A).indicator (1 : ((Z × ℝ) × ℝ) → ℝ≥0∞)) :=
      measurable_const.indicator (hF hA)
    rw [lintegral_prod _ hJ.aemeasurable,lintegral_prod _ hm.aemeasurable]
    have hh (p : Z × ℝ) : (∫⁻ u, (F ⁻¹' A).indicator 1 (p,u) ∂ν) =
        if p.1 ∈ good then l p.1 else g p := by
      by_cases h : p.1 ∈ good
      · rw [ite_eq_left h]; apply lintegral_congr; intro u
        by_cases hA' : draw (p.1,u) ∈ A <;> simp [F,g,h,hA']
      · rw [ite_eq_right h,← show (∫⁻ _ : ℝ, g p ∂ν) = g p by simp]
        apply lintegral_congr; intro u
        by_cases hA' : draw p ∈ A <;> simp [F,g,h,hA']
    simp_rw [hh]
    have hl : Measurable l := hm.lintegral_prod_right'
    have hG : Measurable (fun p : Z × ℝ => if p.1 ∈ good then l p.1 else g p) :=
      (hl.comp measurable_fst).piecewise hC hm
    rw [lintegral_prod _ hG.aemeasurable]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ good <;> simp [hz,l]
  · intro z hz
    have hz' : z.1 ∈ good := hz
    filter_upwards [hnear z.1 hz'] with u hu
    simpa only [F,ite_eq_left hz'] using hu
  · intro z hz u
    have hz' : z.1 ∉ good := hz
    simp only [F,ite_eq_right hz']

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] in
theorem freeze_context_bad {r ε : ℝ} (good : Set Z) (hg : MeasurableSet good)
    {base : Z → ℝ} {draw : Z × ℝ → ℝ}
    (hd : MeasurePreserving draw (ρ.prod ν) μ)
    (hnear : ∀ z ∈ good, ∀ᵐ u ∂ν, dist (r⁻¹*(draw (z,u)-base z)) u ≤ ε) :
    (ρ.prod ν) (freeze_context good hg hd hnear).goodᶜ = ρ goodᶜ := by
  change (ρ.prod ν) (Prod.fst ⁻¹' good)ᶜ = _
  rw [← preimage_compl, ← prod_univ,Measure.prod_prod,measure_univ,mul_one]

/-- The context-dependent transfer for raw, possibly random draws also on bad
    contexts. Their values are fixed within the selection proof. -/
theorem sampled_context_region {s n : ℕ} (G : Topology s n)
    {Z : ℕ → Type*} [∀ j, MeasurableSpace (Z j)]
    {ρ : ∀ j, Measure (Z j)} [∀ j, IsProbabilityMeasure (ρ j)]
    {r ε : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hε : ∀ j, 0 ≤ ε j)
    (hεt : Tendsto ε atTop (𝓝 0))
    {good : ∀ j, Set (Z j)} (hg : ∀ j, MeasurableSet (good j))
    {base : ∀ j, Z j → ℝ} {draw : ∀ j, Z j × ℝ → ℝ}
    (hdraw : ∀ j, MeasurePreserving (draw j) ((ρ j).prod ν) μ)
    (hnear : ∀ j z, z ∈ good j → ∀ᵐ u ∂ν, dist ((r j)⁻¹*(draw j (z,u)-base j z)) u ≤ ε j)
    (hbad : Tendsto (fun j => ρ j (good j)ᶜ) atTop (𝓝 0)) : RobustRegion G μ ⊆ RobustRegion G ν := by
  apply context_zoom_region G (ρ := fun j => (ρ j).prod ν) hr hε hεt
    (fun j => freeze_context (good j) (hg j) (hdraw j) (hnear j))
  simpa only [freeze_context_bad] using hbad

#print axioms Network.Source.freeze_context_bad
#print axioms Network.Source.sampled_context_region
end Network.Source
