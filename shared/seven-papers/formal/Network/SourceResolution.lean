import Network.SourceInformation

namespace Network
open Filter MeasureTheory
open scoped _root_.Topology

variable {K : Set ℝ} (T : SeparatedPartitions K) {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Pass from partition depths to arbitrary positive grid resolutions, with
    explicit comparison constants, not just a geometric subsequence. -/
theorem partition_information (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {a : ℝ} (h : PartitionDimension T μ a) : HasInformationDimension μ a := by
  have hs := T.separation_pos
  have hl := T.lambda_pos
  let b := 1/T.lambda
  have hb : 1 < b := (lt_div_iff₀ hl).mpr (by simpa using T.lambda_lt_one)
  have hb' := zero_lt_one.trans hb
  let j (t : ℝ) := ⌊Real.logb b (t*T.separation)⌋₊
  let L (t : ℝ) := Real.logb 2 t
  let M (t : ℝ) := (j t : ℝ) * windowScaleBits T
  have hw := windowScaleBits_pos T
  have ht : Tendsto (fun t : ℝ => t*T.separation) atTop atTop :=
    tendsto_id.atTop_mul_const hs
  have hj : Tendsto j atTop atTop :=
    tendsto_nat_floor_atTop.comp ((Real.tendsto_logb_atTop hb).comp ht)
  have hL : Tendsto L atTop atTop := Real.tendsto_logb_atTop (by norm_num)
  have hM : Tendsto M atTop atTop := (tendsto_natCast_atTop_atTop.comp hj).atTop_mul_const hw
  have hbds (t : ℝ) (ht' : 1 ≤ t*T.separation) :
      b^(j t) ≤ t*T.separation ∧ t*T.separation < b^(j t+1) := by
    have h1 := Real.logb_nonneg hb ht'
    have h2 := zero_lt_one.trans_le ht'
    constructor
    · rw [← Real.rpow_natCast,← Real.le_logb_iff_rpow_le hb h2]
      exact Nat.floor_le h1
    · rw [← Real.rpow_natCast,← Real.logb_lt_iff_lt_rpow hb h2,Nat.cast_add,Nat.cast_one]
      exact Nat.lt_floor_add_one _
  have hrat : Tendsto (fun t => M t / L t) atTop (𝓝 1) := by
    let c := Real.logb 2 T.separation
    have hu := (hL.const_div_atTop c).const_add 1
    have hd := (hL.const_div_atTop (c - windowScaleBits T)).const_add 1
    rw [add_zero] at hu hd
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hd hu
    · filter_upwards [ht.eventually_ge_atTop 1,eventually_gt_atTop (1 : ℝ)] with t ht' ht₀
      have hp := zero_lt_one.trans ht₀
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
        (mul_pos hp hs) (hbds t ht').2.le
      rw [Real.logb_mul hp.ne' hs.ne',Real.logb_pow,Nat.cast_add,Nat.cast_one] at hlog
      have hL' : 0 < L t := Real.logb_pos (by norm_num) ht₀

      rw [show (1:ℝ) = L t/L t from (div_self hL'.ne').symm, ← add_div]
      apply div_le_div_of_nonneg_right _ hL'.le
      unfold M L c windowScaleBits
      unfold b at hlog
      linarith
    · filter_upwards [ht.eventually_ge_atTop 1,eventually_gt_atTop (1 : ℝ)] with t ht' ht₀
      have hp := zero_lt_one.trans ht₀
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
        (pow_pos hb' _) (hbds t ht').1
      rw [Real.logb_mul hp.ne' hs.ne',Real.logb_pow] at hlog
      have hL' : 0 < L t := Real.logb_pos (by norm_num) ht₀

      rw [show (1:ℝ) = L t/L t from (div_self hL'.ne').symm, ← add_div]
      apply div_le_div_of_nonneg_right _ hL'.le
      unfold M L c windowScaleBits
      unfold b at hlog
      linarith
  have hc : Tendsto (fun t => partitionEntropy T μ (j t) / L t) atTop (𝓝 a) := by
    have hz := (h.comp hj).mul hrat
    rw [mul_one] at hz
    apply hz.congr'
    filter_upwards [hM.eventually_gt_atTop 0] with t ht'
    exact div_mul_div_cancel₀ ht'.ne'
  let D := b/T.separation
  let C := Real.logb 2 (2*(D*T.diameter)+2)
  have hu := hc.add (hL.const_div_atTop C)
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hc hu
  · filter_upwards [ht.eventually_ge_atTop 1,eventually_gt_atTop (1:ℝ)] with t ht' ht₀
    refine div_le_div_of_nonneg_right (partition_le_grid T hK hμ (zero_lt_one.trans ht₀) (j t) ?_)
      (Real.logb_pos (by norm_num) ht₀).le
    have hh := (hbds t ht').1
    unfold b at hh
    rw [div_pow,one_pow,div_le_iff₀ (by positivity),mul_assoc] at hh
    exact hh
  · filter_upwards [ht.eventually_ge_atTop 1,eventually_gt_atTop (1:ℝ)] with t ht' ht₀

    rw [← add_div]
    refine div_le_div_of_nonneg_right (grid_le_partition T hK hμ (zero_lt_one.trans ht₀) (j t) ?_)
      (Real.logb_pos (by norm_num) ht₀).le
    have hh := (hbds t ht').2
    rw [pow_succ,show b^(j t) = 1/T.lambda^(j t) by unfold b; rw [div_pow,one_pow],
      div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity)] at hh
    unfold D
    rw [le_div_iff₀ hs,mul_right_comm]
    exact hh.le

#print axioms Network.partition_information

end Network
