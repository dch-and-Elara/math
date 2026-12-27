import Network.FormatPureRMSUpper
import Network.FormatPureRMSLower
import Network.FormatDimension

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology

variable {s n : ℕ} {G : Topology s n}

theorem format_pure_rms_slack {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (P : FormatPureSources G) {v : ℝ}
    (hv : formatUpperInfoDimension μ < v) {u : Rate G} (hu : u ∈ DiscreteVanishingRegion G) :
    scaleSource G v⁻¹ u ∈ FormatPureRMSRegion P μ := by
  have h : MapsTo (scaleSource G v⁻¹) (DiscreteVanishingLimits G) (FormatPureRMSLimits P μ) :=
    fun _ => format_pure_dyadic_achievable hμ P
      (by simpa only [← (format_upper_info_dimension μ hμ).1] using hv)
  exact h.closure (continuous_scaleSource G _) hu

/-- With positive upper information dimension the compact-source RMS
    region is exactly the preimage of the discrete vanishing-error region
    by scaling the source coordinates. All wire rates retain their units. -/
theorem format_pure_compact_RMS_region {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (P : FormatPureSources G) (hα : 0 < formatUpperInfoDimension μ) :
    FormatPureRMSRegion P μ = (scaleSource G (formatUpperInfoDimension μ)) ⁻¹' DiscreteVanishingRegion G := by
  let α := formatUpperInfoDimension μ
  have he : formatPrefixUpperDimension μ 2 = α := (format_upper_info_dimension μ hμ).1.symm
  apply le_antisymm
  · apply closure_minimal _ (isClosed_closure.preimage (continuous_scaleSource G α))
    intro z hz
    have h : MapsTo (fun u : ℝ => scaleSource G u z) (Ioo 0 α) (DiscreteVanishingLimits G) :=
      fun _ hu => format_pure_dyadic_converse_slack hμ P hu.1 (by rw [he]; exact hu.2) hz
    have hmem : α ∈ closure (Ioo 0 α) := by
      rw [closure_Ioo hα.ne]
      exact ⟨hα.le,le_rfl⟩
    exact h.closure (continuous_scaleSource_parameter G z) hmem
  · intro z hz
    let u := scaleSource G α z
    have h : MapsTo (fun v : ℝ => scaleSource G v⁻¹ u) (Ioi α) (FormatPureRMSRegion P μ) :=
      fun _ hv => format_pure_rms_slack hμ P hv hz
    have hc : ContinuousAt (fun v : ℝ => scaleSource G v⁻¹ u) α :=
      (continuous_scaleSource_parameter G u).continuousAt.comp (continuous_id.continuousAt.inv₀ hα.ne')
    have ha : α ∈ closure (Ioi α) := by rw [closure_Ioi]; exact show α ≤ α from le_rfl
    have hm := hc.continuousWithinAt.mem_closure ha h
    change scaleSource G α⁻¹ (scaleSource G α z) ∈ closure (closure (FormatPureRMSLimits P μ)) at hm
    rwa [closure_closure,scaleSource_mul,inv_mul_cancel₀ hα.ne',scaleSource_one] at hm

/-- At dimension zero, every feasible finite discrete rate has arbitrary
    positive reductions in the wire budgets (and their limit in closure). -/
theorem format_pure_zero_positive_budgets {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (P : FormatPureSources G) (hα : formatUpperInfoDimension μ = 0)
    {d : Fin s → ℕ} {b : Fin n → ℕ} (f : Discrete G d b 2 2) (hf : ZeroError G f)
    {N t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    ((normalized G d b N).1,fun w => t*(normalized G d b N).2 w) ∈ FormatPureRMSRegion P μ := by
  have hd : normalized G d b (N/t) ∈ DiscreteRegion G := subset_closure ⟨d,b,N/t,div_pos hN ht,f,hf,rfl⟩
  have h := format_pure_rms_slack hμ P (v := t) (by rwa [hα]) (discreteRegion_subset_vanishing G hd)
  have he : scaleSource G t⁻¹ (normalized G d b (N/t)) =
      ((normalized G d b N).1,fun w => t*(normalized G d b N).2 w) := by
    apply Prod.ext <;> funext i <;> simp only [scaleSource,normalized] <;> field_simp
  exact he ▸ h

/-- A zero-dimensional law allows the wire rates of any routable finite
    source profile to tend to zero in closure. The graph and demands stay
    fixed throughout the limiting procedure. -/
theorem format_pure_zero_routed_endpoint {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (P : FormatPureSources G) (hα : formatUpperInfoDimension μ = 0)
    {d : Fin s → ℕ} {b : Fin n → ℕ} (f : Discrete G d b 2 2) (hf : ZeroError G f)
    {N : ℝ} (hN : 0 < N) :
    ((normalized G d b N).1, 0) ∈ FormatPureRMSRegion P μ := by
  have h : MapsTo (fun t : ℝ =>
      ((normalized G d b N).1, fun w => t*(normalized G d b N).2 w))
      (Ioi 0) (FormatPureRMSRegion P μ) := fun _ ht =>
    format_pure_zero_positive_budgets hμ P hα f hf hN ht
  have hc : Continuous (fun t : ℝ =>
      ((normalized G d b N).1, fun w => t*(normalized G d b N).2 w)) :=
    continuous_const.prodMk (continuous_pi fun _ => continuous_id.mul continuous_const)
  have h0 : (0:ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact show (0:ℝ) ≤ 0 from le_rfl
  have hz := h.closure hc h0
  simpa only [zero_mul,closure_closure,FormatPureRMSRegion,Pi.zero_def] using hz
#print axioms Network.format_pure_compact_RMS_region
#print axioms Network.format_pure_zero_positive_budgets
#print axioms Network.format_pure_zero_routed_endpoint

end Network
