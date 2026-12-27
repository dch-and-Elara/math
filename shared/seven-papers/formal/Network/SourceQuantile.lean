import Network.SourceMixture
import Mathlib.Probability.CDF

namespace Network.Source
open Filter Set MeasureTheory ProbabilityTheory
open scoped _root_.Topology ENNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

noncomputable def clipUnit (x : ℝ) := min 1 (max 0 x)

theorem clipUnit_mem (x : ℝ) : clipUnit x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clipUnit_eq {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : clipUnit x = x := by
  simp [clipUnit,max_eq_right h.1,min_eq_right h.2]

noncomputable def unitQuantile (μ : Measure ℝ) (u : ℝ) :=
  sInf {x ∈ Icc (0:ℝ) 1 | clipUnit u ≤ cdf μ x}

variable (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0)
include hμ

private theorem cdf_unit_one : cdf μ 1 = 1 := by
  have hae : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hμ
  have hm : μ (Iic (1:ℝ)) = 1 := mem_ae_iff_prob_eq_one measurableSet_Iic |>.mp
    (hae.mono fun _ hx => hx.2)
  rw [cdf_eq_real,measureReal_def,hm,ENNReal.toReal_one]

omit hμ [IsProbabilityMeasure μ] in
private theorem quantile_bdd (u : ℝ) : BddBelow {x ∈ Icc (0:ℝ) 1 | clipUnit u ≤ cdf μ x} :=
  ⟨0,fun _ h => h.1.1⟩

private theorem quantile_ne (u : ℝ) : {x ∈ Icc (0:ℝ) 1 | clipUnit u ≤ cdf μ x}.Nonempty :=
  ⟨1,⟨zero_le_one,le_rfl⟩,by rw [cdf_unit_one hμ]; exact (clipUnit_mem u).2⟩

theorem unitQuantile_spec (u : ℝ) :
    unitQuantile μ u ∈ Icc (0:ℝ) 1 ∧ clipUnit u ≤ cdf μ (unitQuantile μ u) := by
  let q := unitQuantile μ u
  have hq : q ∈ Icc (0:ℝ) 1 := by
    refine ⟨le_csInf (quantile_ne hμ u) (fun _ h => h.1.1),?_⟩
    exact csInf_le (quantile_bdd u) (quantile_ne hμ u |>.choose_spec) |>.trans
      (quantile_ne hμ u |>.choose_spec |>.1.2)
  refine ⟨hq,?_⟩
  rw [← (cdf μ).iInf_Ioi_eq q]
  apply le_ciInf
  intro t
  obtain ⟨x,hx,hxt⟩ := exists_lt_of_csInf_lt (quantile_ne hμ u) t.property
  exact hx.2.trans (monotone_cdf μ hxt.le)

theorem unitQuantile_le (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    unitQuantile μ u ≤ t ↔ clipUnit u ≤ cdf μ t :=
  ⟨fun h => (unitQuantile_spec hμ u).2.trans (monotone_cdf μ h),
    fun h => csInf_le (quantile_bdd u) ⟨ht,h⟩⟩

theorem unitQuantile_measurable : Measurable (unitQuantile μ) := by
  apply Monotone.measurable
  intro u v huv
  apply (unitQuantile_le hμ u (unitQuantile_spec hμ v).1).mpr
  exact (min_le_min le_rfl (max_le_max le_rfl huv)).trans (unitQuantile_spec hμ v).2

theorem unitQuantile_preserving : MeasurePreserving (unitQuantile μ) (intervalUniform 0 1) μ := by
  have hmeas := unitQuantile_measurable hμ
  refine ⟨hmeas,?_⟩
  let _ : IsProbabilityMeasure (intervalUniform 0 1) := (interval_spec (by norm_num : (0:ℝ) < 1)).1
  have hU : intervalUniform 0 1 = volume.restrict (Icc (0:ℝ) 1) := by
    simp [intervalUniform,Real.volume_Icc]
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hmeas measurableSet_Iic,hU,Measure.restrict_apply (hmeas measurableSet_Iic)]
  by_cases ht : t < 0
  · have hq : unitQuantile μ ⁻¹' Iic t = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu =>
      ht.not_ge ((unitQuantile_spec hμ u).1.1.trans hu)
    have hz : μ (Iic t) = 0 := measure_mono_null (t := (Icc (0:ℝ) 1)ᶜ)
      (fun _ hy hy' => ht.not_ge (hy'.1.trans hy)) hμ
    rw [hq,empty_inter,measure_empty,hz]
  by_cases ht' : 1 ≤ t
  · have hq : unitQuantile μ ⁻¹' Iic t = univ := Set.eq_univ_iff_forall.mpr fun u =>
      (unitQuantile_spec hμ u).1.2.trans ht'
    have hae : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hμ
    have h1 : μ (Iic t) = 1 := mem_ae_iff_prob_eq_one measurableSet_Iic |>.mp
      (hae.mono fun _ hx => hx.2.trans ht')
    rw [hq,univ_inter,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,h1]
  · have htt : t ∈ Icc (0:ℝ) 1 := ⟨le_of_not_gt ht,le_of_not_ge ht'⟩
    have hq : unitQuantile μ ⁻¹' Iic t ∩ Icc (0:ℝ) 1 = Icc 0 (cdf μ t) := by
      ext u
      refine ⟨fun h => ⟨h.2.1,?_⟩,fun h => ?_⟩
      · have hh := (unitQuantile_le hμ u htt).mp h.1
        rwa [clipUnit_eq h.2] at hh
      · have hu : u ∈ Icc (0:ℝ) 1 := ⟨h.1,h.2.trans (cdf_le_one μ t)⟩
        exact ⟨(unitQuantile_le hμ u htt).mpr (by simpa [clipUnit_eq hu] using h.2),hu⟩
    rw [hq,Real.volume_Icc,sub_zero,ofReal_cdf]

theorem unitQuantile_near {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, |cdf μ t-t| ≤ δ) (u : ℝ) :
    dist (unitQuantile μ u) (clipUnit u) ≤ δ := by
  let q := unitQuantile μ u
  have hq := unitQuantile_spec hμ u
  have hu := clipUnit_mem u
  rw [Real.dist_eq,abs_le]
  refine ⟨by linarith [(abs_le.mp (h q hq.1)).2,hq.2],?_⟩
  by_cases hh : clipUnit u+δ ≤ 1
  · have ht : clipUnit u+δ ∈ Icc (0:ℝ) 1 := ⟨add_nonneg hu.1 hδ,hh⟩
    have hb := (abs_le.mp (h _ ht)).1
    have hle := (unitQuantile_le hμ u ht).mpr (by linarith)
    linarith
  · linarith [hq.1.2]

#print axioms Network.Source.unitQuantile_preserving
#print axioms Network.Source.unitQuantile_near
end Network.Source
