import Network.SourceGrid

namespace Network

open MeasureTheory Filter Set
open scoped _root_.Topology

variable {K : Set ℝ} (T : SeparatedPartitions K) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a : ℝ}

def PartitionDimension (μ : Measure ℝ) (a : ℝ) : Prop :=
  Tendsto (fun j : ℕ => partitionEntropy T μ j / (j * windowScaleBits T)) atTop (𝓝 a)

theorem information_partition (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (h : HasInformationDimension μ a) : PartitionDimension T μ a := by
  let t (j : ℕ) := (1/T.lambda)^j / T.separation
  let C := Real.logb 2 (2*((1/T.separation)*T.diameter)+2)
  have hs := T.separation_pos
  have hl := T.lambda_pos
  have hw := windowScaleBits_pos T
  have h1 : 1 < 1/T.lambda := (lt_div_iff₀ hl).mpr (by simpa using T.lambda_lt_one)
  have ht : Tendsto t atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt h1).atTop_div_const hs
  have hn : Tendsto (fun j : ℕ => (j : ℝ)*windowScaleBits T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hw
  have hlgt (j : ℕ) : Real.logb 2 (t j) = j * windowScaleBits T - Real.logb 2 T.separation := by
    unfold t windowScaleBits
    rw [Real.logb_div (by positivity) hs.ne',Real.logb_pow]
  have ht' : Tendsto (fun j : ℕ => gridEntropy μ (t j) / (j * windowScaleBits T))
      atTop (𝓝 a) := by
    have hr := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (hn.const_div_atTop (Real.logb 2 T.separation))
    have hx := (h.comp ht).mul hr
    rw [sub_zero,mul_one] at hx
    apply hx.congr'
    filter_upwards [ht.eventually_gt_atTop 1,hn.eventually_gt_atTop 0] with j hj hj'
    have hp := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hj
    change gridEntropy μ (t j) / Real.logb 2 (t j) *
      (1 - Real.logb 2 T.separation / (j * windowScaleBits T)) = _
    rw [show (1 : ℝ) - Real.logb 2 T.separation / (j * windowScaleBits T) =
        Real.logb 2 (t j) / (j * windowScaleBits T) by
      rw [hlgt,sub_div,div_self hj'.ne']]
    field_simp
  have hz := ht'.sub (hn.const_div_atTop C)
  rw [sub_zero] at hz
  have he (j : ℕ) : t j * T.lambda^j = 1/T.separation := by
    unfold t
    rw [div_pow,one_pow]
    field_simp
  have hp (j : ℕ) : 0 < t j := by unfold t; positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hz ht'
  · intro j
    simp only [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr
      (grid_le_partition T hK hμ (hp j) j (he j).le)) (by positivity)
  · intro j
    refine div_le_div_of_nonneg_right (partition_le_grid T hK hμ (hp j) j ?_) (by positivity)
    rw [atomGap,mul_left_comm,he]
    field_simp
    exact le_rfl

theorem partition_le_sliding (hμ : μ Kᶜ = 0) (h : PartitionDimension T μ a) :
    a ≤ slidingDimension T μ hμ := by
  have ht : Tendsto (fun j : ℕ => (j : ℝ)*windowScaleBits T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (windowScaleBits_pos T)
  have he := h.sub (ht.const_div_atTop (partitionEntropy T μ 0))
  rw [sub_zero] at he
  apply le_of_tendsto_of_tendsto he (slidingDimension_tendsto T μ hμ)
  refine Eventually.of_forall fun j => ?_
  simp only [← sub_div]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (windowScaleBits_pos T).le)
  simpa only [windowEntropy,zero_add] using maximal_window_ge T μ hμ 0 j

theorem sliding_eq_of_information (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (h : HasInformationDimension μ (assouadDim K)) :
    slidingDimension T μ hμ = assouadDim K :=
  le_antisymm (sliding_le_assouad T hμ)
    (partition_le_sliding T hμ (information_partition T hK hμ h))

variable {s n : ℕ} (G : Topology s n)

theorem common_dimension_regions (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hpos : 0 < assouadDim K) (hlt : assouadDim K < 1)
    (h : HasInformationDimension μ (assouadDim K)) :
    ExactRegion G K = (scaleSource G (assouadDim K)) ⁻¹' DiscreteRegion G ∧
    RobustRegion G μ = (scaleSource G (assouadDim K)) ⁻¹' DiscreteVanishingRegion G ∧
    (ExactRegion G K = RobustRegion G μ ↔ DiscreteRegion G = DiscreteVanishingRegion G) := by
  obtain ⟨P,_⟩ := assouad_partitions hK hlt (ρ := 1/2) (by norm_num) (by norm_num)
  have he := sliding_eq_of_information P hK hμ h
  have hd := assouad_subcritical_region G hK hpos hlt
  have hr := sliding_robust_region G P hK hμ (he.symm ▸ hpos)
  rw [he] at hr
  refine ⟨hd,hr,?_⟩
  rw [hd,hr]
  have hsur : Function.Surjective (scaleSource G (assouadDim K)) := by
    intro z
    refine ⟨scaleSource G (assouadDim K)⁻¹ z,?_⟩
    rw [scaleSource_mul,mul_inv_cancel₀ hpos.ne',scaleSource_one]
  exact hsur.preimage_injective.eq_iff

#print axioms Network.information_partition
#print axioms Network.sliding_eq_of_information
#print axioms Network.common_dimension_regions
end Network
