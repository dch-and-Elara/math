import Network.FormatCentral

namespace Network

open Set MeasureTheory ProbabilityTheory
open scoped _root_.Topology NNReal

variable {A : Type} {s d b : ℕ} {S : SideInfo s} {w : Fin s → ℕ}

def formatPullbackDecoder (f : IndexCode S d b A ℝ)
    (pack : (i : Fin s) → (Fin d → A) → Block (w i))
    (unpack : (i : Fin s) → Block (w i) → Fin d → A) : FormatCentralDecoder S w b where
  decode i z := pack i (f.decode i (z.1, fun j => unpack j (z.2 j)))

/-- Fix the mask before composing charts with actual side ports. A
    positive-mass original success event transfers to the intrinsic law,
    after which central choice and the realized-fiber argument apply. -/
theorem format_chart_mask_linear [MeasurableSpace A] (μ : Measure (Fin s → Fin d → A))
    (f : IndexCode S d b A ℝ)
    (pack : (i : Fin s) → (Fin d → A) → Block (w i))
    (unpack : (i : Fin s) → Block (w i) → Fin d → A)
    (hm : ∀ i, Measurable (pack i))
    (hchart : ∀ᵐ x ∂μ, ∀ i, unpack i (pack i (x i)) = x i)
    (hwin : μ {x | ∀ i, f.decode i (f.send x, fun j => x j) = x i} ≠ 0)
    (ν : Measure (Source w)) (hν : μ.map (fun x i => pack i (x i)) = ν)
    (hthin : let F := Prod.fst '' FormatCentralFeasible (formatPullbackDecoder f pack unpack)
      interior F = ∅ → ν F = 0)
    (hchoice : let D := formatPullbackDecoder f pack unpack
      (interior (Prod.fst '' FormatCentralFeasible D)).Nonempty →
      ∃ F : Source w → Block b,
        (∀ x ∈ interior (Prod.fst '' FormatCentralFeasible D), (x,F x) ∈ FormatCentralFeasible D) ∧
        ∀ V : Set (Source w), IsOpen V → V.Nonempty →
          ∃ z ∈ V, FormatRegularPoint (formatIndexTopology S) (formatCentralMap D F) z) :
    ∃ g : FormatHeterogeneousLinear S w b, FormatHeterogeneousExact g := by
  let D := formatPullbackDecoder f pack unpack
  let F (x : Source w) := f.send fun i => unpack i (x i)
  let e (x : Fin s → Fin d → A) : Source w := fun i => pack i (x i)
  apply format_central_sections D ν F _ hthin hchoice
  intro h0
  obtain ⟨B,hB,hBm,hBn⟩ := exists_measurable_superset_of_null h0
  have he : Measurable e := Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i)
  have hpre : μ (e ⁻¹' B) = 0 := by
    rw [← Measure.map_apply he hBm, hν]
    exact hBn
  apply hwin
  apply measure_mono_null (t := e ⁻¹' B ∪ {x | ¬ ∀ i, unpack i (pack i (x i)) = x i}) _
    (measure_union_null hpre (ae_iff.mp hchart))
  intro x hx
  by_cases hc : ∀ i, unpack i (pack i (x i)) = x i
  · refine Or.inl (hB ?_)
    change ∀ i, pack i (f.decode i
      (f.send fun j => unpack j (pack j (x j)), fun j => unpack j (pack j (x j)))) = pack i (x i)
    simpa only [hc] using (fun i => congrArg (pack i) (hx i))
  · exact Or.inr hc

/-- A width below the common intrinsic dimension threshold excludes
    all positive-mass masks above that threshold. -/
theorem format_mask_width_exclusion {Ω M : Type*} [MeasurableSpace Ω] [Countable M]
    (μ : Measure Ω) (mask : Ω → M) (Win : Set Ω) (dim : M → Fin s → ℕ)
    {a : ℕ} {rate : ℝ} (hwidth : (b:ℝ) < rate*a)
    (hrate : ∀ g : GraphLinearIndexCode S a b, GraphLinearExact g → rate*a ≤ b)
    (hdiagram : ∀ m, μ (Win ∩ mask ⁻¹' {m}) ≠ 0 →
      ∃ g : FormatHeterogeneousLinear S (dim m) b, FormatHeterogeneousExact g) :
    μ Win ≤ μ {x | ¬ ∀ i, a ≤ dim (mask x) i} := by
  apply format_success_escapes_masks μ mask Win (fun m => ∀ i, a ≤ dim m i)
  intro m hm
  by_contra hn
  obtain ⟨g,hg⟩ := hdiagram m hn
  obtain ⟨lin,hlin⟩ := format_linear_restrict_equal hm g hg
  exact hwidth.not_ge (hrate lin hlin)

/-- Apply the intrinsic-width restriction and the simultaneous lower-tail
    estimate to the same rank variables. The rounding is applied to the
    threshold, after evaluating the true mask. -/
theorem format_mask_success_exponential {Ω M : Type*} [MeasurableSpace Ω] [Countable M]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (mask : Ω → M) (Win : Set Ω)
    (rank : M → Fin s → Fin d → ℕ) {m mean t rate : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ mean)
    (hwidth : (b:ℝ) < rate * (⌊t*d⌋₊ : ℕ))
    (hrate : ∀ g : GraphLinearIndexCode S ⌊t*d⌋₊ b, GraphLinearExact g → rate * (⌊t*d⌋₊ : ℕ) ≤ b)
    (hdiagram : ∀ z, μ (Win ∩ mask ⁻¹' {z}) ≠ 0 →
      ∃ g : FormatHeterogeneousLinear S (fun i => ∑ k, rank z i k) b, FormatHeterogeneousExact g)
    (hindep : ∀ i, iIndepFun (fun k x => (rank (mask x) i k : ℝ)) μ)
    (hm : ∀ i k, AEMeasurable (fun x => (rank (mask x) i k : ℝ)) μ)
    (hX : ∀ i k, ∀ᵐ x ∂μ, (rank (mask x) i k : ℝ) ∈ Icc 0 m)
    (hmean : ∀ i k, ∫ x, (rank (mask x) i k : ℝ) ∂μ = mean) :
    μ.real Win ≤ s * Real.exp (-((mean-t)*d)^2 / (2*d*((‖m‖₊:ℝ)/2)^2)) := by
  have hw := format_mask_width_exclusion μ mask Win (fun z i => ∑ k, rank z i k)
    hwidth hrate hdiagram
  apply format_dimension_success_bound μ (fun i k x => (rank (mask x) i k : ℝ))
    m mean t ht hindep hm hX hmean Win
  apply hw.trans (measure_mono _)
  intro x hx
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  apply Set.mem_iUnion.mpr ⟨i,?_⟩
  change ∑ k, (rank (mask x) i k : ℝ) < t*d
  have hh : ((∑ k, rank (mask x) i k : ℕ):ℝ) < (⌊t*d⌋₊ : ℝ) := by exact_mod_cast hi
  push_cast at hh
  exact hh.trans_le (Nat.floor_le (mul_nonneg ht0 (Nat.cast_nonneg _)))

/-- A positive-probability event on which every group has the maximal
    intrinsic width suffices for the almost-sure converse. -/
theorem format_mask_ae_width {Ω M : Type*} [MeasurableSpace Ω] [Countable M]
    (μ : Measure Ω) (mask : Ω → M) (Win : Set Ω) (dim : M → Fin s → ℕ)
    {a : ℕ} {rate : ℝ} (hWin : μ Winᶜ = 0)
    (htop : μ {x | ∀ i, a ≤ dim (mask x) i} ≠ 0)
    (hrate : ∀ g : GraphLinearIndexCode S a b, GraphLinearExact g → rate*a ≤ b)
    (hdiagram : ∀ m, μ (Win ∩ mask ⁻¹' {m}) ≠ 0 →
      ∃ g : FormatHeterogeneousLinear S (dim m) b, FormatHeterogeneousExact g) : rate*a ≤ b := by
  let Top := {x | ∀ i, a ≤ dim (mask x) i}
  have hpos : μ (Win ∩ Top) ≠ 0 := by
    intro hz
    apply htop
    apply measure_mono_null (t := (Win ∩ Top) ∪ Winᶜ) _ (measure_union_null hz hWin)
    intro x hx
    by_cases h : x ∈ Win
    · exact Or.inl ⟨h,hx⟩
    · exact Or.inr h
  by_contra! hwidth
  have hz (m : M) : μ ((Win ∩ Top) ∩ mask ⁻¹' {m}) = 0 := by
    by_contra! hm
    have hsub : (Win ∩ Top) ∩ mask ⁻¹' {m} ⊆ Win ∩ mask ⁻¹' {m} :=
      fun _ hx => ⟨hx.1.1,hx.2⟩
    have hwin : μ (Win ∩ mask ⁻¹' {m}) ≠ 0 := fun he =>
      hm (measure_mono_null hsub he)
    obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hm
    have hd : ∀ i, a ≤ dim m i := by
      have he : mask x = m := hx.2
      exact he ▸ hx.1.2
    obtain ⟨g,hg⟩ := hdiagram m hwin
    obtain ⟨lin,hlin⟩ := format_linear_restrict_equal hd g hg
    exact hwidth.not_ge (hrate lin hlin)
  exact hpos (measure_mono_null (t := ⋃ m, (Win ∩ Top) ∩ mask ⁻¹' {m})
    (fun x hx => mem_iUnion.mpr ⟨mask x,hx,rfl⟩) (measure_iUnion_null hz))

#print axioms Network.format_chart_mask_linear
#print axioms Network.format_mask_width_exclusion
#print axioms Network.format_mask_success_exponential
#print axioms Network.format_mask_ae_width

end Network
