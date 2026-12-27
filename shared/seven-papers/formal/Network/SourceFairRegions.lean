import Network.SourceFair

namespace Network.Cantor

open MeasureTheory Filter
open scoped _root_.Topology ENNReal

variable {a r : ℝ}

/-- The contraction realizing each dimension in the open interval. -/
noncomputable def ratio (a : ℝ) := 1 / (2 : ℝ)^(a⁻¹)

theorem ratio_spec (ha : 0 < a) (hu : a < 1) :
    0 < ratio a ∧ ratio a < 1/2 ∧ (1/ratio a)^a = 2 := by
  unfold ratio
  refine ⟨by positivity,one_div_lt_one_div_of_lt (by norm_num) ?_,?_⟩
  · exact Real.self_lt_rpow_of_one_lt (by norm_num) (one_lt_inv₀ ha |>.mpr hu)
  · rw [one_div_one_div,← Real.rpow_mul (by norm_num),inv_mul_cancel₀ ha.ne',Real.rpow_one]

theorem fair_partition (hr : 0 < r) (hu : r < 1/2) (_ha : 0 < a)
    (he : (1/r)^a = 2) : PartitionDimension (tree hr hu) (fairLaw r) a := by
  have hw : a * windowScaleBits (tree hr hu) = 1 := by
    change a * Real.logb 2 (1/r) = 1
    rw [← Real.logb_rpow_eq_mul_logb_of_pos (by positivity),he,
      Real.logb_self_eq_one (by norm_num)]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  rw [fair_entropy hr hu,eq_div_iff (mul_pos (Nat.cast_pos.mpr hj)
    (windowScaleBits_pos _)).ne',mul_left_comm,hw,mul_one]

theorem fair_dimensions (hr : 0 < r) (hu : r < 1/2) (ha : 0 < a) (he : (1/r)^a = 2) :
    assouadDim (carrier r) = a ∧ HasInformationDimension (fairLaw r) a := by
  let _ : IsProbabilityMeasure (fairLaw r) := probability hr hu (fun _ => fair)
  have hm : fairLaw r (carrier r)ᶜ = 0 := supported hr hu (fun _ => fair)
  have h := fair_partition hr hu ha he
  have hl := partition_le_sliding _ hm h
  have hd := (digits hr hu).dimension_le hr (by linarith) ha.le (by simpa using he.symm)
  exact ⟨le_antisymm hd (hl.trans (sliding_le_assouad _ hm)),
    partition_information _ (compact hr (by linarith)) hm h⟩

theorem atomless (hr : 0 < r) (hu : r < 1/2) : NullSingletonClass (fairLaw r) := by
  constructor
  intro x
  have hb (j : ℕ) : fairLaw r {x} ≤ ((2:ℝ≥0∞)⁻¹)^j := by
    rw [← fair_cylinder hr hu j ((tree hr hu).label j x)]
    exact measure_mono (Set.singleton_subset_iff.mpr rfl)
  let _ : IsProbabilityMeasure (fairLaw r) := probability hr hu (fun _ => fair)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  have hh : (fairLaw r {x}).toReal ≤ 0 := by
    apply ge_of_tendsto ht
    exact Eventually.of_forall fun j => by
      simpa using ENNReal.toReal_mono (by finiteness) (hb j)
  exact (ENNReal.toReal_eq_zero_iff _ |>.mp (le_antisymm hh ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top _ _)

variable {s n : ℕ} (G : Topology s n)

/-- No partition, dimension, or source-law hypothesis remains for the fair construction. -/
theorem fair_regions (ha : 0 < a) (hu : a < 1) :
    let K := carrier (ratio a)
    let μ := fairLaw (ratio a)
    IsCompact K ∧ IsProbabilityMeasure μ ∧ μ.support = K ∧ NullSingletonClass μ ∧
    assouadDim K = a ∧ HasInformationDimension μ a ∧
    ExactRegion G K = (scaleSource G a) ⁻¹' DiscreteRegion G ∧
    RobustRegion G μ = (scaleSource G a) ⁻¹' DiscreteVanishingRegion G := by
  obtain ⟨hr,hr',he⟩ := ratio_spec ha hu
  have hK := compact hr (by linarith)
  let _ : IsProbabilityMeasure (fairLaw (ratio a)) := probability hr hr' (fun _ => fair)
  have hm : fairLaw (ratio a) (carrier (ratio a))ᶜ = 0 := supported hr hr' (fun _ => fair)
  obtain ⟨hd,hi⟩ := fair_dimensions hr hr' ha he
  have h := common_dimension_regions G hK hm (by rwa [hd]) (by rwa [hd]) (by rwa [hd])
  rw [hd] at h
  exact ⟨hK,inferInstance,full_support hr hr' (fun _ => fair) (fun _ _ => by simp),
    atomless hr hr',hd,hi,h.1,h.2.1⟩

#print axioms Network.Cantor.fair_dimensions
#print axioms Network.Cantor.fair_regions
end Network.Cantor
