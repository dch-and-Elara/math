import Network.FormatLawClosure

namespace Network

open Set MeasureTheory Filter
open scoped ENNReal

variable {m : ℕ} {D : FormatDefinability} {T : FormatLawChartTheory m D} {μ : Measure (Block m)}

def formatLawStratum (L : FormatLayeredAtlas D T μ) (r : ℕ) : Set (Block m) :=
  if r = 0 then L.layer 0 else L.layer r \ L.layer (r-1)

theorem format_law_stratum_ae (L : FormatLayeredAtlas D T μ) (r : ℕ) :
    {x | L.atlas.rank (L.atlas.tag x) = r} =ᵐ[μ] formatLawStratum L r := by
  filter_upwards [L.rank_layer] with x hx
  cases r with
  | zero => simpa [formatLawStratum] using hx 0
  | succ r =>
    simp only [formatLawStratum,Nat.succ_ne_zero,ite_false,Set.mem_sdiff,Nat.succ_sub_one]
    rw [← hx (r+1), ← hx r]
    omega

theorem format_law_layer_measurable (L : FormatLayeredAtlas D T μ) (r : ℕ) :
    MeasurableSet (L.layer r) := by
  obtain ⟨A,hA,he⟩ := L.layer_cover r
  rw [he]
  exact .iUnion fun k => T.belowMeasurable r (A k) (hA k)

theorem format_law_layer_mass_eq (L K : FormatLayeredAtlas D T μ) (r : ℕ) :
    μ (L.layer r) = μ (K.layer r) :=
  le_antisymm (K.layer_max r _ (L.layer_cover r)) (L.layer_max r _ (K.layer_cover r))

/-- The intrinsic distribution is determined by consecutive maximal masses. -/
theorem format_law_stratum_mass_eq [IsFiniteMeasure μ] (L K : FormatLayeredAtlas D T μ) (r : ℕ) :
    μ (formatLawStratum L r) = μ (formatLawStratum K r) := by
  cases r with
  | zero => exact format_law_layer_mass_eq L K 0
  | succ r =>
    simp only [formatLawStratum,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    rw [measure_sdiff (L.layer_mono (Nat.le_succ r)) (format_law_layer_measurable L r).nullMeasurableSet
      (measure_ne_top _ _),
      measure_sdiff (K.layer_mono (Nat.le_succ r)) (format_law_layer_measurable K r).nullMeasurableSet
      (measure_ne_top _ _),format_law_layer_mass_eq L K r,format_law_layer_mass_eq L K (r+1)]

/-- The mean in the coding theorem is the finite weighted sum of the
    original maximal-layer probabilities. -/
theorem format_law_mean_strata [IsFiniteMeasure μ] (L : FormatLayeredAtlas D T μ) :
    formatAtlasMean L.atlas μ = ∑ r ∈ Finset.range (m+1), (r:ℝ) * μ.real (formatLawStratum L r) := by
  classical
  let A (r : ℕ) := {x | L.atlas.rank (L.atlas.tag x) = r}
  have hA (r : ℕ) : MeasurableSet (A r) :=
    ((measurable_of_countable L.atlas.rank).comp L.tag_measurable) (measurableSet_singleton r)
  have hsum (x : Block m) : (L.atlas.rank (L.atlas.tag x):ℝ) =
      ∑ r ∈ Finset.range (m+1), (A r).indicator (fun _ => (r:ℝ)) x := by
    rw [Finset.sum_eq_single (L.atlas.rank (L.atlas.tag x))]
    · simp [A]
    · intro r _ hr
      simp [A,Ne.symm hr]
    · intro hn
      exact (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (L.rank_le _)))).elim
  unfold formatAtlasMean
  simp_rw [hsum]
  rw [integral_finsetSum (Finset.range (m+1))
    (f := fun (r : ℕ) => (A r).indicator (fun _ => (r:ℝ)))
    (fun r _ => (integrable_const (r:ℝ)).indicator (hA r))]
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_indicator_const _ (hA r),smul_eq_mul,mul_comm]
  exact congrArg (fun y : ℝ≥0∞ => (r:ℝ)*y.toReal) (measure_congr (format_law_stratum_ae L r))

/-- The almost-sure cutoff is precisely the maximum rank with positive
    mass in the original maximal layer decomposition. -/
theorem format_law_top_stratum [IsProbabilityMeasure μ] (L : FormatLayeredAtlas D T μ) :
    IsGreatest {r | μ (formatLawStratum L r) ≠ 0} (formatLawTop L) := by
  refine ⟨?_,?_⟩
  · change μ (formatLawStratum L (formatLawTop L)) ≠ 0
    rw [← measure_congr (format_law_stratum_ae L (formatLawTop L))]
    exact format_law_top_pos L
  · intro r hr
    change μ (formatLawStratum L r) ≠ 0 at hr
    rw [← measure_congr (format_law_stratum_ae L r)] at hr
    by_contra! h
    apply hr
    apply measure_mono_null _ (ae_iff.mp (format_law_top_ae L))
    intro x hx
    change L.atlas.rank (L.atlas.tag x) = r at hx
    exact fun hy => h.not_ge (hx ▸ hy)

/-- In one real coordinate the maximal zero-dimensional layer captures
    exactly the atomic part. The two external dimension facts are that
    zero-dimensional definable sets are finite and singletons have rank zero. -/
theorem format_law_scalar_mean {T : FormatLawChartTheory 1 D} {μ : Measure (Block 1)}
    [IsProbabilityMeasure μ] (L : FormatLayeredAtlas D T μ)
    (hfinite : ∀ A, T.Below 0 A → A.Finite) (hsingle : ∀ x, T.Below 0 {x}) :
    formatAtlasMean L.atlas μ = μ.real {x | μ {x} = 0} := by
  classical
  let A : Set (Block 1) := {x | μ {x} ≠ 0}
  obtain ⟨C,hC,hL⟩ := L.layer_cover 0
  have hcount : (L.layer 0).Countable := by rw [hL]; exact countable_iUnion fun j => (hfinite _ (hC j)).countable
  have hnull : μ (L.layer 0 \ A) = 0 := by
    let B := L.layer 0 \ A
    have : Countable B := (hcount.mono sdiff_subset).to_subtype
    have hsub : B ⊆ ⋃ y : B, {(y:Block 1)} := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,rfl⟩
    exact measure_mono_null hsub (measure_iUnion_null fun y => not_not.mp y.property.2)
  have hsub : A ⊆ L.layer 0 := by
    intro x hx
    by_contra hn
    let U (j : ℕ) : Set (Block 1) := if j = 0 then {x} else L.layer 0
    have hU : (⋃ j, U j) = {x} ∪ L.layer 0 := by
      apply Subset.antisymm
      · apply iUnion_subset
        intro j
        by_cases hj : j = 0 <;> simp [U,hj]
      · exact union_subset (by simpa [U] using subset_iUnion U 0)
          (by simpa [U] using subset_iUnion U 1)
    have hB : FormatCountableCover (T.Below 0) ({x} ∪ L.layer 0) := by
      rw [← hU]
      apply formatCover_iUnion
      intro j
      by_cases hj : j = 0
      · simpa [U,hj] using (show FormatCountableCover (T.Below 0) {x} from
          ⟨fun _ => {x},fun _ => hsingle x,iUnion_const _ |>.symm⟩)
      · simpa [U,hj] using L.layer_cover 0
    have hmass : μ ({x} ∪ L.layer 0) = μ (L.layer 0) :=
      le_antisymm (L.layer_max 0 _ hB) (measure_mono subset_union_right)
    have hs : ({x} ∪ L.layer 0) \ L.layer 0 = {x} := by ext y; simp [hn]
    apply hx
    rw [← hs,measure_sdiff subset_union_right (format_law_layer_measurable L 0).nullMeasurableSet
      (measure_ne_top _ _),hmass,tsub_self]
  have hno : ∀ᵐ x ∂μ, x ∉ L.layer 0 \ A := ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hnull)
  have ha : A =ᵐ[μ] L.layer 0 := by
    filter_upwards [hno] with x hx
    exact ⟨fun h => hsub h,fun h => by by_contra hn; exact hx ⟨h,hn⟩⟩
  have hrank : ∀ᵐ x ∂μ, (L.atlas.rank (L.atlas.tag x):ℝ) =
      (Aᶜ).indicator (fun _ => (1:ℝ)) x := by
    filter_upwards [ha,L.rank_layer] with x hx hL
    have hle := L.rank_le (L.atlas.tag x)
    by_cases hh : x ∈ A
    · have hr := (hL 0).mpr (hx.mp hh)
      simp [hh,Nat.le_zero.mp hr]
    · have hr : L.atlas.rank (L.atlas.tag x) = 1 := by
        have hz : ¬ L.atlas.rank (L.atlas.tag x) ≤ 0 := fun h => hh (hx.mpr ((hL 0).mp h))
        omega
      simp [hh,hr]
  have hAc : MeasurableSet Aᶜ :=
    ((hcount.mono hsub).measurableSet).compl
  rw [formatAtlasMean,integral_congr_ae hrank,integral_indicator_const _ hAc,smul_eq_mul,mul_one]
  congr 1
  ext x
  simp [A]

/-- The two operational thresholds expressed using the original strata,
    with the maximal positive-mass stratum identified explicitly. -/
theorem format_strata_closed_rates {s : ℕ} (S : SideInfo s) (H : FormatLawRateGeometry D T)
    (μ : Measure (Block m)) [IsProbabilityMeasure μ] :
    ∃ (L : FormatLayeredAtlas D T μ) (rTop : ℕ),
      IsGreatest {r | μ (formatLawStratum L r) ≠ 0} rTop ∧
      FormatLawClosedRates D S μ false =
        Ici ((∑ r ∈ Finset.range (m+1), (r:ℝ) * μ.real (formatLawStratum L r)) * formatLinearRate S) ∧
      FormatLawClosedRates D S μ true = Ici ((rTop:ℝ) * formatLinearRate S) := by
  obtain ⟨L,hwin,hae⟩ := format_maximal_layers_closed_rates S H μ
  rw [format_law_mean_strata L] at hwin
  exact ⟨L,formatLawTop L,format_law_top_stratum L,hwin,hae⟩

/-- The same statements use closures of limits of physical width ratios
    once the language is closed under definable preimages. -/
theorem format_strata_actual_closures {s : ℕ} (S : SideInfo s) (H : FormatLawRateGeometry D T)
    (hpre : ∀ {X Y : Type} {g : X → Y} {U : Set Y}, D.Map g → D.Rel U → D.Rel (g ⁻¹' U))
    (μ : Measure (Block m)) [IsProbabilityMeasure μ] :
    ∃ (L : FormatLayeredAtlas D T μ) (rTop : ℕ),
      IsGreatest {r | μ (formatLawStratum L r) ≠ 0} rTop ∧
      closure (FormatLawLimits D S μ false) =
        Ici ((∑ r ∈ Finset.range (m+1), (r:ℝ) * μ.real (formatLawStratum L r)) * formatLinearRate S) ∧
      closure (FormatLawLimits D S μ true) = Ici ((rTop:ℝ) * formatLinearRate S) := by
  obtain ⟨L⟩ := format_maximal_layers_to_atlas D T μ
  obtain ⟨hwin,hae⟩ := format_law_actual_closures (S := S) H hpre μ L
  rw [format_law_mean_strata L] at hwin
  exact ⟨L,formatLawTop L,format_law_top_stratum L,hwin,hae⟩
#print axioms Network.format_strata_closed_rates
#print axioms Network.format_strata_actual_closures
#print axioms Network.format_law_scalar_mean
end Network
