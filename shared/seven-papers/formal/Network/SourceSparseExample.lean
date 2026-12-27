import Network.SourceSparse
import Network.SourceCantorCosts

namespace Network.Cantor
open Filter MeasureTheory
open scoped _root_.Topology

variable {r a : ℝ}

theorem sparse_information (hr : 0 < r) (hu : r < 1/2) :
    HasInformationDimension (law r sparse) 0 := by
  let _ := probability hr hu sparse
  apply partition_information (tree hr hu) (compact hr (by linarith)) (supported hr hu sparse)
  simpa only [PartitionDimension,level_entropy,← div_div,zero_div] using
    sparse_average.div_const (windowScaleBits (tree hr hu))

theorem sparse_sliding (hr : 0 < r) (hu : r < 1/2) (ha : 0 < a) (he : (1/r)^a = 2)
    [IsProbabilityMeasure (law r sparse)] :
    slidingDimension (tree hr hu) (law r sparse) (supported hr hu sparse) = a := by
  let T := tree hr hu
  have hm := supported hr hu sparse
  have h1 := (sliding_le_assouad T hm).trans_eq (fair_dimensions hr hu ha he).1
  apply le_antisymm h1
  apply le_of_tendsto_of_tendsto (fair_partition hr hu ha he)
    (slidingDimension_tendsto T _ hm)
  refine Eventually.of_forall fun m => ?_
  obtain ⟨l,hl⟩ := sparse_bursts m
  apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (windowScaleBits_pos T).le)
  rw [fair_entropy hr hu,← burst_window hr hu sparse l m hl]
  exact maximal_window_ge _ _ hm _ _

/-- A full support, atomless, singular law of zero grid information dimension
    whose positive sliding dimension gives nonzero robust broadcast cost. -/
theorem sparse_example (q : ℕ) (ha : 0 < a) (hu : a < 1) :
    let S := fanoIndex q
    let r := ratio a
    let μ := law r sparse
    IsProbabilityMeasure μ ∧ μ.support = carrier r ∧ NullSingletonClass μ ∧
    μ ⟂ₘ volume ∧ HasInformationDimension μ 0 ∧
    assouadDim (carrier r) = a ∧
    IsLeast (Source.symmetricCosts S (RobustRegion (Source.indexDAG S) μ)) (a * 3^q) := by
  obtain ⟨hr,hr',he⟩ := ratio_spec ha hu
  let _ := probability hr hr' sparse
  have hK := compact hr (by linarith)
  have hm := supported hr hr' sparse
  have hs := sparse_sliding hr hr' ha he
  have hz := (hausdorff_singular ha hu).2.1
  have h := sliding_robust_region (Source.indexDAG (fanoIndex q)) (tree hr hr') hK hm
    (by rwa [hs])
  rw [hs] at h
  refine ⟨inferInstance,full_support hr hr' sparse sparse_positive,
    burst_atomless hr hr' sparse sparse_bursts,
    ⟨_,hK.measurableSet.compl,hm,by rwa [compl_compl]⟩,sparse_information hr hr',
    (fair_dimensions hr hr' ha he).1,?_⟩
  rw [h]
  exact (Source.fano_scaled_cost q ha).2

#print axioms Network.Cantor.sparse_sliding
#print axioms Network.Cantor.sparse_example
end Network.Cantor
