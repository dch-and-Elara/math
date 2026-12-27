import Network.SourceDyadicLaw
import Network.SourceVaryingTransfer
import Network.SourceVaryingHausdorff
import Network.SourceVaryingInformation
import Network.SourceNearProgressions

namespace Network.Cantor.Varying
open Filter Set MeasureTheory MeasureTheory.Measure
open scoped _root_.Topology ENNReal NNReal

theorem dyadic_range : range (Cantor.point (1/2)) = Icc (0:ℝ) 1 := by
  have h : (fairLaw (1/2)).support = Icc (0:ℝ) 1 := by
    rw [dyadic_eq_interval]
    exact (Source.interval_spec (by norm_num : (0:ℝ) < 1)).2
  have hc := Cantor.compact (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hsup : (fairLaw (1/2)).support ⊆ Cantor.carrier (1/2) := by
    apply Measure.support_subset_of_isClosed hc.isClosed
    change ∀ᵐ y ∂(Measure.infinitePi (fun _ : ℕ => fair)).map (Cantor.point (1/2)),
      y ∈ Cantor.carrier (1/2)
    rw [ae_map_iff (p := fun y => y ∈ Cantor.carrier (1/2)) (Cantor.continuous_point
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)).measurable.aemeasurable hc.measurableSet]
    exact Eventually.of_forall fun x => mem_range_self x
  rw [h] at hsup
  exact Subset.antisymm (by rintro _ ⟨x,rfl⟩; exact Cantor.point_bounds (by norm_num) (by norm_num) x) hsup

theorem burst_full {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    assouadDim (burstProfile hr hr').carrier = 1 := by
  let P := burstProfile hr hr'
  let δ (k : ℕ) := 2*((1/2-r)/(((k^3:ℕ):ℝ)+1))+(1/2:ℝ)^k
  have hlim : Tendsto δ atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => k^3) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_self_pow (by decide) k) tendsto_id
    have ht : Tendsto (fun k : ℕ => ((k^3:ℕ):ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hpow)
    simpa only [δ,mul_zero,zero_add] using ((ht.const_div_atTop (1/2-r)).const_mul 2).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  apply Source.near_progressions_full
  intro n hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds (one_div_pos.mpr hn'))).exists
  refine ⟨0,P.len (k^3)/n,div_pos (P.len_pos _) hn',fun i hi => ?_⟩
  let t := (i:ℝ)/n
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hn').mpr (by exact_mod_cast hi)⟩
  obtain ⟨x,hx⟩ := dyadic_range.symm ▸ ht
  let y : Bits := fun j => if j < k^3 then 0 else x (j-k^3)
  have hy : P.leftEnd y (k^3) = 0 := by
    unfold Profile.leftEnd
    apply Finset.sum_eq_zero
    intro j hj
    simp [y,Finset.mem_range.mp hj]
  have hy' : (fun i => y (k^3+i)) = x := by ext j; simp [y,Nat.not_lt.mpr (Nat.le_add_right _ _)]
  refine ⟨P.point y,mem_range_self _,?_⟩
  rw [P.point_after (k^3),hy,hy',zero_add,zero_add,
    show (i:ℝ)*(P.len (k^3)/n) = P.len (k^3)*t by unfold t; ring,
    ← hx,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (P.len_pos _),← Real.dist_eq]
  exact (mul_le_mul_of_nonneg_left ((burst_zoom_bound hr hr' k x).trans hk.le) (P.len_pos _).le).trans_eq
    (by ring)

theorem burst_hausdorff {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    let hr := (Cantor.ratio_spec ha ha').1
    let hr' := (Cantor.ratio_spec ha ha').2.1
    dimH (burstProfile hr hr').carrier = ENNReal.ofReal a := by
  dsimp only
  let r := Cantor.ratio a
  have hr : 0 < r := (Cantor.ratio_spec ha ha').1
  have hr' : r < 1/2 := (Cantor.ratio_spec ha ha').2.1
  let P := burstProfile hr hr'
  have hlog : a*(-Real.log r) = Real.log 2 := ratio_log_dim ha ha'
  have hN : Real.log r < 0 := Real.log_neg hr (by linarith)
  have hl := burst_length_log hr hr'
  have hup (u : ℝ) (hu : a < u) : μH[u] P.carrier ≤ 1 := by
    apply P.hausdorff_upper (ha.trans hu)
    have hlim := (hl.const_mul u).const_add (Real.log 2)
    have hneg : Real.log 2 + u*Real.log r < 0 := by nlinarith
    filter_upwards [hlim.eventually (gt_mem_nhds hneg),eventually_gt_atTop (0:ℕ)] with n hn hn'
    have hnp := Nat.cast_pos (α := ℝ).mpr hn'
    change Real.log 2 + u*(Real.log (P.len n)/n) < 0 at hn
    have hmul := mul_lt_mul_of_pos_right hn hnp
    rw [add_mul,zero_mul,mul_assoc,div_mul_cancel₀ _ hnp.ne'] at hmul
    apply (Real.log_le_log_iff (mul_pos (by positivity) (Real.rpow_pos_of_pos (P.len_pos _) _)) zero_lt_one).mp
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (P.len_pos _) _).ne',Real.log_pow,
      Real.log_rpow (P.len_pos _),Real.log_one]
    linarith
  have hlo (u : ℝ) (hu : 0 < u) (hu' : u < a) : μH[u] P.carrier ≠ 0 := by
    apply P.hausdorff_lower hu hr (burstRatio_ge hr')
    have hlim := (hl.const_mul u).const_add (Real.log 2)
    have hpos : 0 < Real.log 2 + u*Real.log r := by nlinarith
    filter_upwards [hlim.eventually (lt_mem_nhds hpos),eventually_gt_atTop (0:ℕ)] with n hn hn'
    have hnp := Nat.cast_pos (α := ℝ).mpr hn'
    change 0 < Real.log 2 + u*(Real.log (P.len n)/n) at hn
    have hmul := mul_lt_mul_of_pos_right hn hnp
    rw [add_mul,zero_mul,mul_assoc,div_mul_cancel₀ _ hnp.ne'] at hmul
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos (P.len_pos _) _)).mp
    rw [Real.log_pow,Real.log_rpow (P.len_pos _),one_div,Real.log_inv]
    linarith
  change dimH P.carrier = _
  apply le_antisymm
  · by_contra! hn
    obtain ⟨u,hu,hu'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hn
    have haU : a < (u:ℝ) := by
      simpa [ENNReal.toReal_ofReal ha.le] using ENNReal.toReal_strict_mono (by finiteness) hu
    exact hu'.not_ge (dimH_le_of_hausdorffMeasure_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hup u haU)))
  · by_contra! hn
    obtain ⟨u,hu,hu'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hn
    have haU : (u:ℝ) < a := by
      simpa [ENNReal.toReal_ofReal ha.le] using ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hu'
    have hup : 0 < (u:ℝ) := by exact_mod_cast (zero_le.trans_lt hu)
    exact hu.not_ge (le_dimH_of_hausdorffMeasure_ne_zero (hlo u hup haU))

set_option maxHeartbeats 1000000 in
theorem second_source {s n : ℕ} (G : Topology s n) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ ⟂ₘ volume ∧
      IsCompact μ.support ∧ dimH μ.support = ENNReal.ofReal a ∧ assouadDim μ.support = 1 ∧
      HasInformationDimension μ a ∧ RobustRegion G μ ⊆ RobustRegion G (Source.intervalUniform 0 1) := by
  let r := Cantor.ratio a
  have hr : 0 < r := (Cantor.ratio_spec ha ha').1
  have hr' : r < 1/2 := (Cantor.ratio_spec ha ha').2.1
  let P := burstProfile hr hr'
  have hH : dimH P.carrier = ENNReal.ofReal a := burst_hausdorff ha ha'
  have hn : volume P.carrier = 0 := by
    have hlt : dimH P.carrier < (1:ℝ≥0∞) := by
      rw [hH,← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ha'
    have hz := hausdorffMeasure_of_dimH_lt (s := P.carrier) (d := (1:ℝ≥0)) (by simpa using hlt)
    simpa only [NNReal.coe_one,hausdorffMeasure_real] using hz
  refine ⟨P.law,inferInstance,P.atomless,⟨P.carrierᶜ,P.compact.measurableSet.compl,P.law_supported,
    by simpa only [compl_compl] using hn⟩,P.support_eq.symm ▸ P.compact,P.support_eq.symm ▸ hH,
    P.support_eq.symm ▸ burst_full hr hr',P.information hr hr' (burstRatio_ge hr') (ratio_log_dim ha ha')
    (burst_length_log hr hr'),?_⟩
  rw [← dyadic_eq_interval]
  exact burst_robust_transfer G hr hr'

#print axioms Network.Cantor.Varying.second_source
end Network.Cantor.Varying
