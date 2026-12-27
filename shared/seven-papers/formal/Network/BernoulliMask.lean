import Network.FormatAtlasPacking
import Network.BernoulliTail

namespace Network

open Set MeasureTheory ProbabilityTheory

/-- The rank-one part of a scalar atlas. -/
def formatScalarRankOne {A I : Type} (atlas : FormatSymbolAtlas A I) : Set A :=
  {x | atlas.rank (atlas.tag x) = 1}

theorem format_scalar_rank_one_measurable {A I : Type} [MeasurableSpace A] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Countable I] (atlas : FormatSymbolAtlas A I)
    (htag : Measurable atlas.tag) : MeasurableSet (formatScalarRankOne atlas) :=
  ((measurable_of_countable atlas.rank).comp htag) (measurableSet_singleton 1)

theorem format_scalar_rank_indicator {A I : Type} (atlas : FormatSymbolAtlas A I)
    (hcap : ∀ j, atlas.rank j ≤ 1) (x : A) :
    (atlas.rank (atlas.tag x) : ℝ) = (formatScalarRankOne atlas).indicator (1 : A → ℝ) x := by
  by_cases hx : atlas.rank (atlas.tag x) = 1
  · have hx' : x ∈ formatScalarRankOne atlas := hx
    simp [hx,indicator_of_mem hx']
  · have hx' : x ∉ formatScalarRankOne atlas := hx
    have hzero : atlas.rank (atlas.tag x) = 0 := by have := hcap (atlas.tag x); omega
    simp [hzero,indicator_of_notMem hx']

/-- Push the actual rank tuple of an iid scalar block forward to the Bernoulli product. -/
theorem format_scalar_mask_block_law {A I : Type} [MeasurableSpace A] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Countable I] (atlas : FormatSymbolAtlas A I)
    (htag : Measurable atlas.tag) (hcap : ∀ j, atlas.rank j ≤ 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (d : ℕ) :
    (Measure.pi (fun _ : Fin d => μ)).map (fun x k => (atlas.rank (atlas.tag (x k)) : ℝ)) =
      Measure.pi (fun _ : Fin d => bernoulliMeasure (1 : ℝ) 0
        ⟨μ.real (formatScalarRankOne atlas), by simp⟩) := by
  simpa only [format_scalar_rank_indicator atlas hcap] using
    (format_bernoulli_indicator_block_law μ (format_scalar_rank_one_measurable atlas htag) d)

/-- The positive-mass singleton values of a scalar source. -/
def formatScalarAtoms (μ : Measure ℝ) : Set ℝ := {x | μ {x} ≠ 0}

theorem format_scalar_atoms_countable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (formatScalarAtoms μ).Countable := by
  simpa [formatScalarAtoms,pos_iff_ne_zero] using
    (Measure.countable_meas_level_set_pos (μ := μ) (g := id) measurable_id)

theorem format_scalar_nonatoms_null_singleton (μ : Measure ℝ) :
    NullSingletonClass (μ.restrict (formatScalarAtoms μ)ᶜ) := by
  constructor
  intro x
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx : μ {x} = 0
  · exact measure_mono_null inter_subset_left hx
  · have he : ({x} : Set ℝ) ∩ (formatScalarAtoms μ)ᶜ = ∅ := by
      ext y
      simp [formatScalarAtoms,hx]
    rw [he,measure_empty]

instance (μ : Measure ℝ) [IsFiniteMeasure μ] : Countable (formatScalarAtoms μ) :=
  (format_scalar_atoms_countable μ).to_subtype

abbrev FormatScalarTag (μ : Measure ℝ) := Option (formatScalarAtoms μ)

instance (μ : Measure ℝ) : MeasurableSpace (FormatScalarTag μ) := ⊤

instance (μ : Measure ℝ) : MeasurableSingletonClass (FormatScalarTag μ) := ⟨fun _ => trivial⟩

noncomputable def formatScalarTag (μ : Measure ℝ) (x : ℝ) : FormatScalarTag μ := by
  classical
  exact if hx : x ∈ formatScalarAtoms μ then some ⟨x,hx⟩ else none

private abbrev scalarChartRank {μ : Measure ℝ} : FormatScalarTag μ → ℕ
  | none => 1
  | some _ => 0

private def scalarChartPack {μ : Measure ℝ} (j : FormatScalarTag μ) (x : ℝ) :
    Block (scalarChartRank j) := match j with
  | none => fun _ => x
  | some _ => 0

private def scalarChartUnpack {μ : Measure ℝ} (j : FormatScalarTag μ) :
    Block (scalarChartRank j) → ℝ := match j with
  | none => fun x => x 0
  | some a => fun _ => a.val

/-- One identity chart on the non-atomic part and one constant chart per atom. -/
noncomputable def formatScalarAtlas (μ : Measure ℝ) : FormatSymbolAtlas ℝ (FormatScalarTag μ) where
  tag := formatScalarTag μ
  rank := scalarChartRank
  pack := scalarChartPack
  unpack := scalarChartUnpack
  inverse x := by
    classical
    by_cases hx : x ∈ formatScalarAtoms μ
    · have he : formatScalarTag μ x = some ⟨x,hx⟩ := dite_eq_left hx
      rw [he]
      rfl
    · have he : formatScalarTag μ x = none := dite_eq_right hx
      rw [he]
      rfl

theorem format_scalar_atlas_rank_cap (μ : Measure ℝ) (j : FormatScalarTag μ) :
    (formatScalarAtlas μ).rank j ≤ 1 := by cases j <;> simp [formatScalarAtlas,scalarChartRank]

@[simp] theorem format_scalar_atlas_rank_one (μ : Measure ℝ) :
    formatScalarRankOne (formatScalarAtlas μ) = (formatScalarAtoms μ)ᶜ := by
  classical
  ext x
  by_cases hx : x ∈ formatScalarAtoms μ <;>
    simp [formatScalarRankOne,formatScalarAtlas,formatScalarTag,scalarChartRank,hx]

theorem format_scalar_atlas_measurable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (formatScalarAtlas μ).tag := by
  classical
  change Measurable (formatScalarTag μ)
  apply measurable_to_countable'
  intro j
  cases j with
  | none =>
    have he : formatScalarTag μ ⁻¹' {none} = (formatScalarAtoms μ)ᶜ := by
      ext x
      by_cases hx : x ∈ formatScalarAtoms μ <;> simp [formatScalarTag,hx]
    rw [he]
    exact (format_scalar_atoms_countable μ).measurableSet.compl
  | some a =>
    have he : formatScalarTag μ ⁻¹' {some a} = {a.val} := by
      ext x
      by_cases hx : x ∈ formatScalarAtoms μ
      · simp [formatScalarTag,hx,Subtype.ext_iff]
      · have hne : x ≠ a.val := fun h => hx (h.symm ▸ a.property)
        simp [formatScalarTag,hx,hne]
    rw [he]
    exact measurableSet_singleton a.val

end Network
