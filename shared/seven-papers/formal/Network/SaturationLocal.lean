import Network.FormatSaturationDAG
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Compactness.Lindelof

namespace Network

open Set MeasureTheory
open scoped _root_.Topology NNReal

variable {s d b : ℕ} {S : SideInfo s}

abbrev SaturationRaw (s d : ℕ) := Fin s → Block d
abbrev SaturationPort (S : SideInfo s) (d b : ℕ) (i : Fin s) :=
  Block b × (S i → Block d)

def saturationInput (f : IndexCode S d b ℝ ℝ) (i : Fin s) (x : SaturationRaw s d) :
    SaturationPort S d b i :=
  (f.send x,fun j => x j.val)

theorem measurable_saturationInput (f : IndexCode S d b ℝ ℝ) (hm : Measurable f.send)
    (i : Fin s) : Measurable (saturationInput f i) :=
  hm.prodMk (Measurable.of_eval fun j => measurable_pi_apply j.val)

private theorem local_open_patch {P : Type*} {Y : Type*} [PseudoEMetricSpace P]
    [PseudoEMetricSpace Y] {f : P → Y} {T : Set P} (h : LocallyLipschitzOn T f)
    {z : P} (hz : z ∈ T) :
    ∃ (C : NNReal) (U : Set P), IsOpen U ∧ z ∈ U ∧ LipschitzOnWith C f (U ∩ T) := by
  obtain ⟨C,V,hV,hLip⟩ := h hz
  obtain ⟨W,hW,hWV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
  obtain ⟨U,hUW,hU,hzU⟩ := mem_nhds_iff.mp hW
  exact ⟨C,U,hU,hzU,hLip.mono (fun _ hx => hWV ⟨hUW hx.1,hx.2⟩)⟩

/-- One measurable positive-mass patch simultaneously localizes all
receivers. Extend each decoder on its selected reached patch to its
original port space, keeping the sender and every output on the patch. -/
theorem saturation_decoder_patch (f : IndexCode S d b ℝ ℝ) (hm : Measurable f.send)
    {μ : Measure (SaturationRaw s d)} {E : Set (SaturationRaw s d)} (hE : MeasurableSet E)
    (hpos : μ E ≠ 0)
    (hloc : ∀ i, LocallyLipschitzOn (saturationInput f i '' E) (f.decode i)) :
    ∃ (K : Set (SaturationRaw s d)) (g : IndexCode S d b ℝ ℝ) (C : NNReal),
      K ⊆ E ∧ MeasurableSet K ∧ μ K ≠ 0 ∧ g.send = f.send ∧ DecoderGains g C ∧
      ∀ x ∈ K, ∀ i, g.decode i (saturationInput f i x) = f.decode i (saturationInput f i x) := by
  classical
  let ports (x : SaturationRaw s d) (i : Fin s) := saturationInput f i x
  let T := ports '' E
  have hT (z : T) (i : Fin s) : z.val i ∈ saturationInput f i '' E := by
    obtain ⟨x,hx,he⟩ := z.property
    exact ⟨x,hx,congrFun he i⟩
  choose C U hOpen hMem hLip using fun (z : T) (i : Fin s) =>
    local_open_patch (hloc i) (hT z i)
  let box (z : T) : Set (∀ i : Fin s, SaturationPort S d b i) :=
    ⋂ i, (fun y : ∀ i : Fin s, SaturationPort S d b i => y i) ⁻¹' U z i
  have hbox (z : T) : IsOpen (box z) :=
    isOpen_iInter_of_finite fun i => (hOpen z i).preimage (continuous_apply i)
  have hcover : T ⊆ ⋃ z : T, box z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_iInter.mpr (hMem ⟨z,hz⟩)⟩
  obtain ⟨r,hr,hrCover⟩ :=
    (HereditarilyLindelofSpace.isLindelof T).elim_countable_subcover box hbox hcover
  let : Countable r := hr.to_subtype
  let patch (z : T) := E ∩ ports ⁻¹' box z
  have hmport : Measurable ports := Measurable.of_eval (measurable_saturationInput f hm)
  have hsub : E ⊆ ⋃ z : r, patch z.val := by
    intro x hx
    obtain ⟨z,hz,hzx⟩ := mem_iUnion₂.mp (hrCover (mem_image_of_mem ports hx))
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hx,hzx⟩
  obtain ⟨z,hz⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (μ := μ) (s := fun z : r => patch z.val) (fun h => hpos (measure_mono_null hsub h))
  choose dec hdec hagree using fun i => (hLip z.val i).extend_pi
  let g : IndexCode S d b ℝ ℝ := ⟨f.send,dec⟩
  refine ⟨patch z.val,g,Finset.univ.sup (C z.val),inter_subset_left,
    hE.inter (hmport ((hbox z.val).measurableSet)),ne_of_gt hz,rfl,?_ ,?_⟩
  · intro i
    exact (hdec i).weaken (Finset.le_sup (Finset.mem_univ i))
  · intro x hx i
    exact (hagree i (show saturationInput f i x ∈
        U z.val i ∩ saturationInput f i '' E from
      ⟨mem_iInter.mp hx.2 i,mem_image_of_mem _ hx.1⟩)).symm

/-- The width bound and same-width linearization for locally Lipschitz
decoders on the actual reached inputs. -/
theorem format_acyclic_saturation_reached (f : IndexCode S d b ℝ ℝ) (A : Finset (Fin s))
    (rank : Fin s → ℕ) (hrank : ∀ i ∈ A, ∀ j : S i, j.val ∈ A → rank j < rank i)
    (hm : Measurable f.send) (G : FormatSaturationMeasure A d b)
    (E : Set (SaturationRaw s d)) (hE : MeasurableSet E) (hvol : volume E ≠ 0)
    (hex : ∀ x ∈ E, ∀ i, f.decode i (saturationInput f i x) = x i)
    (hloc : ∀ i, LocallyLipschitzOn (saturationInput f i '' E) (f.decode i)) :
    A.card*d ≤ b ∧ (b = A.card*d → ∃ g : GraphLinearIndexCode S d b, GraphLinearExact g) := by
  obtain ⟨K,g,L,hKE,hK,hvolK,hsend,hgain,hagree⟩ := saturation_decoder_patch f hm hE hvol hloc
  have hport (i : Fin s) (x : SaturationRaw s d) : saturationInput g i x = saturationInput f i x := by
    simp only [saturationInput,hsend]
  refine format_acyclic_saturation_measure g A rank hrank hgain (hsend.symm ▸ hm)
    G K hK hvolK (fun x hx i => ?_)
  change g.decode i (saturationInput g i x) = x i
  rw [hport,hagree x hx i]
  exact hex x (hKE hx) i

theorem format_acyclic_saturation_local (f : IndexCode S d b ℝ ℝ) (A : Finset (Fin s))
    (rank : Fin s → ℕ) (hrank : ∀ i ∈ A, ∀ j : S i, j.val ∈ A → rank j < rank i)
    (hm : Measurable f.send) (G : FormatSaturationMeasure A d b)
    (E : Set (SaturationRaw s d)) (hE : MeasurableSet E) (hvol : volume E ≠ 0)
    (hex : ∀ x ∈ E, ∀ i, f.decode i (saturationInput f i x) = x i)
    (hloc : ∀ i, LocallyLipschitz (f.decode i)) :
    A.card*d ≤ b ∧ (b = A.card*d → ∃ g : GraphLinearIndexCode S d b, GraphLinearExact g) :=
  format_acyclic_saturation_reached f A rank hrank hm G E hE hvol hex
    (fun i => (hloc i).locallyLipschitzOn)

end Network
