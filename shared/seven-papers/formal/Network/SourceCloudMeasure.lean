import Network.SourceCloud
import Network.SourceCantorCosts

namespace Network.Source.Cloud
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal _root_.Topology

variable {A : Set ℝ} {ν : Measure ℝ} (C : Cloud ν A)

def carrier := (fun z : ℝ × ℝ => z.1+z.2) '' (C.shifts ×ˢ A)

noncomputable def law := (C.offsets.prod ν).map (fun z => z.1+z.2)

theorem mem_carrier {t x : ℝ} (ht : t ∈ C.shifts) (hx : x ∈ A) : t+x ∈ C.carrier :=
  ⟨(t,x),⟨ht,hx⟩,rfl⟩

theorem closed_cloud (hc : IsCompact A) : IsCompact C.carrier :=
  (C.compact.prod hc).image (continuous_fst.add continuous_snd)

theorem carrier_dim (hne : A.Nonempty) : assouadDim C.carrier = 1 := by
  obtain ⟨x,hx⟩ := hne
  apply progression_full
  intro n _
  obtain ⟨a,r,hr,he⟩ := C.row n
  refine ⟨a+x,r,hr,fun i hi => ?_⟩
  let j : Fin (n+1) := ⟨i,by omega⟩
  have hh := C.mem_carrier (t := C.point ⟨n,j⟩) (Or.inr (mem_range_self _)) hx
  rw [he] at hh
  rwa [show a+x+i*r = a+j.val*r+x by dsimp [j]; ring]

theorem carrier_union :
    C.carrier = ⋃ t ∈ C.shifts, (fun x => t+x) '' A := by
  ext z
  constructor
  · rintro ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    exact mem_iUnion₂.mpr ⟨t,ht,x,hx,rfl⟩
  · intro h
    obtain ⟨t,ht,x,hx,rfl⟩ := mem_iUnion₂.mp h
    exact C.mem_carrier ht hx

theorem shifts_countable : C.shifts.Countable := (countable_range C.point).insert _

theorem carrier_hausdorff : dimH C.carrier = dimH A := by
  apply le_antisymm
  · rw [carrier_union,dimH_bUnion C.shifts_countable]
    refine iSup_le fun t => iSup_le fun _ => ?_
    have h : Isometry (fun x : ℝ => t+x) := Isometry.of_dist_eq fun _ _ => dist_add_left _ _ _
    exact (h.dimH_image A).le
  · apply dimH_mono
    intro x hx
    simpa using C.mem_carrier (t := 0) (mem_insert _ _) hx

theorem carrier_null (hz : volume A = 0) : volume C.carrier = 0 := by
  rw [carrier_union]
  apply (measure_biUnion_null_iff C.shifts_countable).mpr
  intro t _
  have he : (fun x : ℝ => t + x) '' A = (fun z => z + (-t)) ⁻¹' A := by
    ext z
    exact ⟨by rintro ⟨x,hx,rfl⟩; simpa [add_assoc,add_comm,add_left_comm] using hx,
      fun h => ⟨z + -t,h,by ring⟩⟩
  rw [he,measure_preimage_add_right,hz]

variable [IsProbabilityMeasure ν]

instance prob : IsProbabilityMeasure C.law :=
  ⟨by rw [law,Measure.map_apply (show Measurable (fun z : ℝ × ℝ => z.1+z.2) by fun_prop) MeasurableSet.univ]
      simp⟩

theorem law_ae {P : ℝ → Prop} (hp : MeasurableSet {z | P z})
    (h : ∀ i, ∀ᵐ x ∂ν, P (C.point i+x)) : ∀ᵐ z ∂C.law, P z := by
  have hm : Measurable (fun z : ℝ × ℝ => z.1+z.2) := measurable_fst.add measurable_snd
  rw [law,ae_map_iff (p := P) hm.aemeasurable hp,
    Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ => P (z.1+z.2)) (hm hp)]
  filter_upwards [C.offsets_ae] with z hz
  obtain ⟨i,rfl⟩ := hz
  exact h i

theorem law_null_original (hc : IsCompact A) : C.law A = 0 := by
  have h := C.law_ae (P := fun z => z ∉ A) hc.measurableSet.compl C.avoid
  simpa using ae_iff.mp h

theorem atomless [NullSingletonClass ν] : NullSingletonClass C.law := by
  constructor
  intro y
  have h := C.law_ae (P := fun z => z ≠ y) (measurableSet_singleton y).compl (by
    intro i
    filter_upwards [show ∀ᵐ x ∂ν, x ≠ y - C.point i by simp [ae_iff]] with x hx
    exact fun he => hx (by linarith))
  simpa using ae_iff.mp h

theorem support (hc : IsCompact A) (hs : ν.support = A) : C.law.support = C.carrier := by
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed (C.closed_cloud hc).isClosed
    refine C.law_ae (P := fun z => z ∈ C.carrier) (C.closed_cloud hc).measurableSet ?_
    intro i
    filter_upwards [ν.support_mem_ae] with x hx
    exact C.mem_carrier (Or.inr (mem_range_self _)) (hs ▸ hx)
  have hi (i : Row) (x : ℝ) (hx : x ∈ A) : C.point i+x ∈ C.law.support := by
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    obtain ⟨B,hb,hB,hxB⟩ := mem_nhds_iff.mp hU
    have ht := (continuous_const.add continuous_id : Continuous fun y : ℝ => C.point i+y)
    have hv := (Measure.mem_support_iff_forall x).mp (show x ∈ ν.support from hs.symm ▸ hx)
      _ ((hB.preimage ht).mem_nhds (show x ∈ (fun y => C.point i+y) ⁻¹' B from hxB))
    apply lt_of_lt_of_le _ (measure_mono hb)
    rw [law,Measure.map_apply (show Measurable (fun z : ℝ × ℝ => z.1+z.2) by fun_prop) hB.measurableSet]
    have hj := ENNReal.mul_pos (C.point_pos i).ne' hv.ne'
    rw [← Measure.prod_prod] at hj
    apply hj.trans_le
    apply measure_mono
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    change z = C.point i at hz
    subst z
    exact hy
  rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
  change t+x ∈ C.law.support
  change t ∈ C.shifts at ht
  rcases ht with h | ⟨i,rfl⟩
  · subst t
    exact Measure.isClosed_support.mem_of_tendsto (C.shrinking.add_const x)
      (Eventually.of_forall fun i => hi i x hx)
  · exact hi i x hx

theorem robust_subset {s n : ℕ} (G : Topology s n) :
    RobustRegion G C.law ⊆ RobustRegion G ν :=
  zoom_region G (r := 1) zero_lt_one (select_translate (τ := C.offsets) (by simp [law]))

#print axioms Network.Source.Cloud.support
#print axioms Network.Source.Cloud.carrier_hausdorff
#print axioms Network.Source.Cloud.robust_subset
end Network.Source.Cloud
