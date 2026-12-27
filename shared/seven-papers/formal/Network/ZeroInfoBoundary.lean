import Network.ZeroInfoAchieve
import Network.ZeroInfoLoss

namespace Network

open Set Filter MeasureTheory ProbabilityTheory
open scoped _root_.Topology ENNReal NNReal

variable {s n : ℕ} {G : Topology s n}

theorem unreachable_positive_variance_converse (P : FormatPureSources G)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hL : MemLp (id : ℝ → ℝ) 2 μ)
    (hV : 0 < variance id μ) :
    FormatPureRMSRegion P μ ⊆ reachableRates G := by
  apply closure_minimal _ isClosed_reachableRates
  intro z hz
  have hn := formatPureRMSRegion_nonnegative P μ (subset_closure hz)
  refine ⟨hn,fun i hi => ?_⟩
  by_contra nz
  have hp : 0 < z.1 i := lt_of_le_of_ne (hn.1 i) (Ne.symm nz)
  obtain ⟨v,hv,hr⟩ : ∃ v, ∃ _ : G.demand v = some i, ¬RawReach G i v := by
    simpa only [Routable,not_forall,not_imp] using hi
  obtain ⟨d,b,N,R,L,f,_,hN,_,hf,hm,hz⟩ := hz
  have ht (a : Fin s) : Tendsto (fun k => (d k a : ℝ)/N k) atTop (𝓝 (z.1 a)) :=
    ((continuous_apply a).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hz))
  have hs : Tendsto (fun k => ((∑ a, d k a : ℕ) : ℝ)/N k) atTop (𝓝 (∑ a, z.1 a)) := by
    simpa only [Nat.cast_sum,Finset.sum_div] using tendsto_finsetSum Finset.univ (fun a _ => ht a)
  have hsp : 0 < ∑ a, z.1 a := hp.trans_le (Finset.single_le_sum (fun j _ => hn.1 j) (Finset.mem_univ i))
  have hfrac : Tendsto (fun k => (d k i : ℝ)/((∑ a, d k a : ℕ) : ℝ)) atTop
      (𝓝 (z.1 i / ∑ a, z.1 a)) :=
    ((ht i).div hs hsp.ne').congr (fun k => div_div_div_cancel_right₀ (hN k).ne' _ _)
  have hvL : Tendsto (fun k => ENNReal.ofReal ((d k i : ℝ)/((∑ a, d k a : ℕ) : ℝ)) *
      ENNReal.ofReal (variance id μ)) atTop
      (𝓝 (ENNReal.ofReal ((z.1 i / ∑ a, z.1 a) * variance id μ))) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hfrac.mul_const (variance id μ))
    apply hh.congr
    intro k
    exact ENNReal.ofReal_mul (by positivity)
  have hle := le_of_tendsto_of_tendsto hvL hm (by
    filter_upwards [hs.eventually (lt_mem_nhds hsp)] with k hk
    have dm : 0 < ∑ a, d k a := by
      exact_mod_cast (div_pos_iff_of_pos_right (hN k)).mp hk
    exact unreachable_block_loss (f k) (format_pure_all_measurable P _ (hf k)) hL i v hv hr dm)
  exact (ENNReal.ofReal_pos.mpr (mul_pos (div_pos hp hsp) hV)).not_ge hle

theorem format_pure_zero_nonpoint_region {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (P : FormatPureSources G) (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0)
    (hα : formatUpperInfoDimension μ = 0) (hn : ¬ ∃ a, μ = Measure.dirac a) :
    FormatPureRMSRegion P μ = reachableRates G := by
  let H := scalar_memLp_of_interval hμ
  exact le_antisymm (unreachable_positive_variance_converse P H (scalar_variance_pos H hn))
    (format_pure_zero_reachable_achievable P hμ hα)

theorem format_pure_zero_interval_nonpoint_region {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (P : FormatPureSources G) (l : ℝ) (w : NNReal) (hw : 0 < w)
    (hμ : μ (Icc l (l+(w:ℝ)))ᶜ = 0)
    (hα : formatIntervalUpperInfoDimension μ l w = 0) (hn : ¬ ∃ a, μ = Measure.dirac a) :
    FormatPureRMSRegion P μ = reachableRates G := by
  have hL := scalar_memLp_of_interval hμ
  apply le_antisymm (unreachable_positive_variance_converse P hL (scalar_variance_pos hL hn))
  obtain ⟨ν,hprob,hν,hdim,he⟩ := format_pure_normalize_interval P μ l w hw hμ
  let := hprob
  rw [he]
  exact format_pure_zero_reachable_achievable P hν (hdim ▸ hα)

theorem scalar_eq_dirac_of_singleton_interval {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a : ℝ} (h : μ (Icc a a)ᶜ = 0) : μ = Measure.dirac a := by
  rw [Icc_self] at h
  have ha : ∀ᵐ x ∂μ, x ∈ ({a} : Finset ℝ) := by
    simp only [Finset.mem_singleton]
    rwa [ae_iff]
  have hm : μ {a} = 1 := (prob_compl_eq_zero_iff (measurableSet_singleton a)).mp h
  simpa [hm] using Measure.ae_mem_finset_iff.mp ha

/-- Corrected zero dimensional boundary, including degenerate intervals.
The extra constraint in the nonpoint case is on source coordinates. -/
theorem format_pure_zero_interval_region {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (P : FormatPureSources G) (l : ℝ) (w : NNReal)
    (hμ : μ (Icc l (l+(w:ℝ)))ᶜ = 0) (hα : formatIntervalUpperInfoDimension μ l w = 0) :
    FormatPureRMSRegion P μ =
      {z ∈ nonnegativeRates G | ∀ i, 0 < z.1 i → Routable G i ∨ ∃ a, μ = Measure.dirac a} := by
  by_cases h : ∃ a, μ = Measure.dirac a
  · obtain ⟨a,rfl⟩ := h
    rw [format_pure_point_region]
    ext z
    simp
  · have hw : 0 < w := by
      by_contra! e
      have hw : w = 0 := le_antisymm e bot_le
      exact h ⟨l,scalar_eq_dirac_of_singleton_interval (by simpa [hw] using hμ)⟩
    rw [format_pure_zero_interval_nonpoint_region P l w hw hμ hα h]
    ext z
    constructor
    · rintro ⟨hn,hr⟩
      exact ⟨hn,fun i hi => .inl (by
        by_contra hy
        exact hi.ne' (hr i hy))⟩
    · rintro ⟨hn,hr⟩
      exact ⟨hn,fun i hi => le_antisymm (le_of_not_gt
        (fun hz => (hr i hz).elim hi h)) (hn.1 i)⟩

theorem dirac_interval_zero_dimension (a l w : ℝ) :
    formatIntervalUpperInfoDimension (Measure.dirac a) l w = 0 := by
  classical
  have h (t : ℝ) : formatIntervalFloorEntropy (Measure.dirac a) l w t = 0 := by
    unfold formatIntervalFloorEntropy shannonBits shannon
    have hz (i : Fin (⌈t*w+1⌉₊+1)) :
        Real.negMulLog (atomMass (Measure.dirac a) (formatIntervalFloorLabel l w t) i) = 0 := by
      by_cases hi : formatIntervalFloorLabel l w t a = i
      · simp [atomMass,hi]
      · simp [atomMass,hi]
    simp only [hz,Finset.sum_const_zero,zero_div]
  unfold formatIntervalUpperInfoDimension
  simp_rw [h,zero_div,limsup_const]

theorem format_pure_zero_closed_interval_region {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (P : FormatPureSources G) {l u : ℝ} (le : l ≤ u)
    (hμ : μ (Icc l u)ᶜ = 0) (hα : formatIntervalUpperInfoDimension μ l (u-l) = 0) :
    FormatPureRMSRegion P μ =
      {z ∈ nonnegativeRates G | ∀ i, 0 < z.1 i → Routable G i ∨ ∃ a, μ = Measure.dirac a} := by
  let w := Real.toNNReal (u-l)
  have hw : (w : ℝ) = u-l := Real.coe_toNNReal _ (sub_nonneg.mpr le)
  apply format_pure_zero_interval_region P l w
  · rwa [hw,add_sub_cancel]
  · rwa [hw]

theorem zeroError_requires_routable {d : Fin s → ℕ} {c : Fin n → ℕ}
    (f : Discrete G d c 2 2) (hf : ZeroError G f) (i : Fin s) (hi : 0 < d i) :
    Routable G i := by
  classical
  intro v hv
  by_contra no
  let x : BinarySources d := fun _ _ => 0
  let y : BinarySources d := fun a _ => if a = i then 1 else 0
  have hr : run G f x v = run G f y v := by
    apply run_eq_of_agree_reachable
    intro a ha
    have ne : a ≠ i := fun e => no (e ▸ ha)
    funext k
    simp [x,y,ne]
  rw [hf x v i hv,hf y v i hv] at hr
  have hh := congrArg (demandLabels G hv) hr
  rw [demandLabels_wanted,demandLabels_wanted] at hh
  have hb := congrFun hh (⟨0,hi⟩ : Fin (d i))
  simp [x,y] at hb

theorem unit_route_certificate_iff :
    (∃ (c : Fin n → ℕ) (f : Discrete G (fun _ => 1) c 2 2), ZeroError G f) ↔
      ∀ i, Routable G i := by
  constructor
  · rintro ⟨_,f,hf⟩ i
    exact zeroError_requires_routable f hf i Nat.one_pos
  · exact unit_route_certificate G

/-- The preimage under zero scaling always accepts the entire
nonnegative rate orthant, on every topology. -/
theorem nonnegative_mem_zero_discrete_preimage {z : Rate G} (hz : z ∈ nonnegativeRates G) :
    z ∈ (scaleSource G 0) ⁻¹' DiscreteVanishingRegion G :=
  subset_closure (zero_source_discrete_limits z hz)

theorem format_pure_zero_all_paths_region {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (P : FormatPureSources G) (l : ℝ) (w : NNReal)
    (hμ : μ (Icc l (l+(w:ℝ)))ᶜ = 0) (hα : formatIntervalUpperInfoDimension μ l w = 0)
    (paths : ∀ i, Routable G i) :
    FormatPureRMSRegion P μ = nonnegativeRates G := by
  rw [format_pure_zero_interval_region P l w hμ hα]
  ext z
  exact ⟨fun h => h.1,fun h => ⟨h,fun i _ => .inl (paths i)⟩⟩

theorem format_pure_zero_corrected_scaling {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (P : FormatPureSources G) (l : ℝ) (w : NNReal)
    (hμ : μ (Icc l (l+(w:ℝ)))ᶜ = 0) (hα : formatIntervalUpperInfoDimension μ l w = 0) :
    FormatPureRMSRegion P μ =
      (scaleSource G 0) ⁻¹' DiscreteVanishingRegion G ∩
        {z ∈ nonnegativeRates G | ∀ i, 0 < z.1 i → Routable G i ∨ ∃ a, μ = Measure.dirac a} := by
  rw [format_pure_zero_interval_region P l w hμ hα]
  ext z
  exact ⟨fun hz => ⟨nonnegative_mem_zero_discrete_preimage hz.1,hz⟩,fun hz => hz.2⟩

/-- The original scaling formula on the nonnegative domain holds at
zero dimension exactly when the law is a point mass or all demands
have paths from their requested sources. -/
theorem zero_scaling_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (P : FormatPureSources G) (l : ℝ) (w : NNReal)
    (hμ : μ (Icc l (l+(w:ℝ)))ᶜ = 0) (hα : formatIntervalUpperInfoDimension μ l w = 0) :
    (FormatPureRMSRegion P μ =
      nonnegativeRates G ∩ (scaleSource G 0) ⁻¹' DiscreteVanishingRegion G) ↔
      (∃ a, μ = Measure.dirac a) ∨ ∀ i, Routable G i := by
  have he : nonnegativeRates G ∩ (scaleSource G 0) ⁻¹' DiscreteVanishingRegion G = nonnegativeRates G :=
    Set.inter_eq_left.mpr (fun _ => nonnegative_mem_zero_discrete_preimage)
  rw [he]
  constructor
  · intro h
    by_cases hpoint : ∃ a, μ = Measure.dirac a
    · exact .inl hpoint
    · apply Or.inr
      intro i
      let z : Rate G := (fun _ => 1,0)
      have hz : z ∈ nonnegativeRates G := ⟨fun _ => zero_le_one,fun _ => le_rfl⟩
      have hr := (format_pure_zero_interval_region P l w hμ hα) ▸ (h ▸ hz : z ∈ FormatPureRMSRegion P μ)
      exact (hr.2 i zero_lt_one).resolve_right hpoint
  · rintro (⟨a,rfl⟩ | paths)
    · exact format_pure_point_region P a
    · exact format_pure_zero_all_paths_region P l w hμ hα paths

#print axioms Network.format_pure_zero_interval_region
#print axioms Network.zero_scaling_iff
#print axioms Network.format_pure_zero_corrected_scaling
#print axioms Network.dirac_interval_zero_dimension
#print axioms Network.unit_route_certificate_iff

end Network
