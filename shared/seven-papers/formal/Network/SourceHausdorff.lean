import Network.SourceFairRegions
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace Network.Cantor
open Set MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal NNReal _root_.Topology

variable {a r : ℝ}

theorem power_identity (hr : 0 < r) (he : (1/r)^a = 2) (j : ℕ) :
    (r^j)^a = ((2:ℝ)⁻¹)^j := by
  rw [one_div,Real.inv_rpow hr.le] at he
  rw [← Real.rpow_natCast_mul hr.le,mul_comm,Real.rpow_mul_natCast hr.le,
    ← he,inv_inv]

theorem hausdorff_upper (hr : 0 < r) (hu : r < 1/2) (ha : 0 < a) (he : (1/r)^a = 2) :
    μH[a] (carrier r) ≤ 1 := by
  let T := tree hr hu
  let S (j : ℕ) (i : Fin (T.size j)) := carrier r ∩ (T.label j ⁻¹' {i})
  let R (j : ℕ) := ENNReal.ofReal (r^j)
  have ht : Tendsto R atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le (by linarith : r < 1))
  have hdiam (j : ℕ) (i : Fin (T.size j)) : Metric.ediam (S j i) ≤ R j := by
    apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist]
    have h : T.label j x = T.label j y :=
      (show T.label j x = i from hx.2).trans (show T.label j y = i from hy.2).symm
    apply ENNReal.ofReal_le_ofReal
    have hh := T.diam_bound j x y hx.1 hy.1 h
    change dist x y ≤ 1 * r^j at hh
    simpa using hh
  have hcov (j : ℕ) : carrier r ⊆ ⋃ i, S j i :=
    fun x hx => mem_iUnion.mpr ⟨T.label j x,hx,rfl⟩
  refine (hausdorffMeasure_le_liminf_sum a (carrier r) R ht S
    (Eventually.of_forall hdiam) (Eventually.of_forall hcov)).trans ?_
  apply liminf_le_of_le
  · exact ⟨0,Eventually.of_forall fun _ => zero_le⟩
  · intro b hb
    obtain ⟨j,hj⟩ := hb.exists
    refine hj.trans ?_
    have hc : T.size j = 2^j := by
      change Fintype.card (Fin j → Fin 2) = _
      simp
    calc
      _ ≤ ∑ _i : Fin (T.size j), (R j)^a := Finset.sum_le_sum fun i _ =>
        ENNReal.rpow_le_rpow (hdiam j i) ha.le
      _ = 1 := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,hc,nsmul_eq_mul,Nat.cast_pow,
          Nat.cast_ofNat,show (R j)^a = ENNReal.ofReal (((2:ℝ)⁻¹)^j) by
            rw [← power_identity hr he,← ENNReal.ofReal_rpow_of_pos (pow_pos hr j)]]
        rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat,← mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by finiteness),one_pow]

theorem hausdorff_lower (hr : 0 < r) (hu : r < 1/2) (ha : 0 < a) (he : (1/r)^a = 2) :
    μH[a] (carrier r) ≠ 0 := by
  let S := digits hr hu
  let C := S.c*r
  have hc := S.c_pos
  have hp : 0 < C := mul_pos hc hr
  let μ := fairLaw r
  let _ : IsProbabilityMeasure μ := probability hr hu (fun _ => fair)
  let _ : NullSingletonClass μ := atomless hr hu
  have hm : μ (carrier r)ᶜ = 0 := supported hr hu (fun _ => fair)
  let w := ENNReal.ofReal (C^a)
  have hw : 0 < w := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp _)
  have hle : w • μ ≤ μH[a] := by
    apply le_hausdorffMeasure a _ 1 zero_lt_one
    intro U hU
    rw [smul_apply,smul_eq_mul]
    rcases eq_or_ne (Metric.ediam U) 0 with hz|hn
    · rw [(Metric.ediam_eq_zero_iff.mp hz).measure_zero μ,mul_zero]
      exact zero_le
    have hne : Metric.ediam U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hU
    let R := (Metric.ediam U).toReal
    have hR : 0 < R := ENNReal.toReal_pos hn hne
    obtain ⟨j,hj,hj'⟩ := S.local_prefix hr (by linarith) hR
    by_cases hh : (U ∩ carrier r).Nonempty
    · obtain ⟨x,hx,hx'⟩ := hh
      let T := tree hr hu
      have hmass : μ U ≤ ((2 : ℝ≥0∞)⁻¹)^j := by
        rw [← fair_cylinder hr hu j (T.label j x)]
        apply measure_mono_ae
        filter_upwards [mem_ae_iff.mpr hm] with y hy
        intro hy'
        have hd : dist y x ≤ R := by
          rw [dist_edist]
          exact ENNReal.toReal_mono hne (Metric.edist_le_ediam_of_mem hy' hx)
        change T.label j y = T.label j x
        simp only [T,tree,SourceDigits.partitions,ite_eq_left hy,ite_eq_left hx']
        exact ((S.prefixLabel_iff _ _ _).mpr (hj' x hx' y hy hd)).symm
      have hh' : C*r^j ≤ R := by unfold C; rw [pow_succ] at hj; linarith
      refine (mul_le_mul_right hmass w).trans ?_
      have h := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hh' ha.le)
      rw [Real.mul_rpow hp.le (by positivity),power_identity hr he,
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_rpow_of_pos hR] at h
      unfold R at h
      rw [ENNReal.ofReal_toReal hne] at h
      exact h
    · have hz : μ U = 0 := measure_mono_null (t := (carrier r)ᶜ) (fun x hx hx' => hh ⟨x,hx,hx'⟩) hm
      rw [hz,mul_zero]
      exact zero_le
  have h := hle (carrier r)
  rw [smul_apply,smul_eq_mul,(prob_compl_eq_zero_iff
    (compact hr (by linarith)).measurableSet).mp hm,mul_one] at h
  exact (hw.trans_le h).ne'

theorem hausdorff_singular (ha : 0 < a) (hu : a < 1) :
    dimH (carrier (ratio a)) = ENNReal.ofReal a ∧
    volume (carrier (ratio a)) = 0 ∧ fairLaw (ratio a) ⟂ₘ volume := by
  obtain ⟨hr,hr',he⟩ := ratio_spec ha hu
  have ht := hausdorff_upper hr hr' ha he
  have hd : dimH (carrier (ratio a)) = ENNReal.ofReal a := by
    rw [ENNReal.ofReal]
    apply dimH_of_hausdorffMeasure_ne_zero_ne_top (d := a.toNNReal)
    · rw [Real.coe_toNNReal _ ha.le]
      exact hausdorff_lower hr hr' ha he
    · rw [Real.coe_toNNReal _ ha.le]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top ht
  have hz : volume (carrier (ratio a)) = 0 := by
    rw [← hausdorffMeasure_real]
    exact (hausdorffMeasure_zero_or_top hu _).resolve_right (ne_top_of_le_ne_top ENNReal.one_ne_top ht)
  exact ⟨hd,hz,⟨_,(compact hr (by linarith)).measurableSet.compl,
    supported hr hr' (fun _ => fair),by rwa [compl_compl]⟩⟩

#print axioms Network.Cantor.hausdorff_singular
end Network.Cantor
