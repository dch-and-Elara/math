import Network.SourceCloudMeasure
import Network.SourceGridShift

namespace Network.Source.Cloud
open Set Filter MeasureTheory
open scoped _root_.Topology

variable {A : Set ℝ} {ν : Measure ℝ} (C : Cloud ν A)

theorem small_cover {t : ℝ} (ht : 0 < t) (hl : 1 ≤ Real.logb 2 t) :
    ∃ J : Finset ℝ, (J.card:ℝ) ≤ 5*(Real.logb 2 t)^2 ∧
      ∀ x ∈ range C.point, ∃ j ∈ J, |t*x-j| ≤ 2 := by
  classical
  let z := Real.logb 2 t
  let N := ⌈z⌉₊
  let J := (head N).image fun i => t*C.point i
  refine ⟨insert 0 J,?_,?_⟩
  · have hj := (Finset.card_insert_le 0 J).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans (head_card N)) 1)
    have h : ((insert 0 J).card:ℝ) ≤ (N:ℝ)*N + 1 := by exact_mod_cast hj
    have hn : (N:ℝ) ≤ 2*z := by
      have h' := Nat.ceil_lt_add_one (zero_le_one.trans hl)
      unfold N z; linarith
    change 1 ≤ z at hl
    change _ ≤ 5*z^2
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg N) hn 2]
  · rintro _ ⟨i,rfl⟩
    by_cases hi : i.1 < N
    · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,head_mem.mpr hi,rfl⟩),
        by simp⟩
    · have he : t ≤ (2:ℝ)^i.1 := by
        rw [← Real.rpow_natCast]
        exact (Real.logb_le_iff_le_rpow (by norm_num) ht).mp
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr (not_lt.mp hi)))
      refine ⟨0,Finset.mem_insert_self _ _,?_⟩
      rw [sub_zero,abs_of_pos (mul_pos ht (C.pos i))]
      apply (mul_le_mul_of_nonneg_left (C.small i) ht.le).trans
      rw [inv_pow,← mul_assoc,← div_eq_mul_inv]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)

variable [IsProbabilityMeasure ν]

theorem entropy_close (hc : IsCompact A) (hs : ν.support = A) {t : ℝ} (ht : 0 < t)
    (hl : 1 ≤ Real.logb 2 t) :
    |gridEntropy C.law t - gridEntropy ν t| ≤ Real.logb 2 (40*(Real.logb 2 t)^2) := by
  classical
  obtain ⟨J,hJ,hj⟩ := C.small_cover ht hl
  let W := 5*(Real.logb 2 t)^2
  have hw : 1 ≤ W := by unfold W; nlinarith
  let π := C.offsets.prod ν
  let X (z : ℝ × ℝ) := z.1+z.2
  have hx : MeasurePreserving X π C.law := ⟨by unfold X; fun_prop,rfl⟩
  have hy : MeasurePreserving Prod.snd π ν := measurePreserving_snd
  have hz : ∀ᵐ z ∂π, z.1 ∈ range C.point :=
    (show MeasurePreserving Prod.fst π C.offsets from measurePreserving_fst).quasiMeasurePreserving.ae
      C.offsets_ae
  have ha : C.law C.carrierᶜ = 0 := by rw [← C.support hc hs]; exact C.law.measure_compl_support
  have hb : ν Aᶜ = 0 := by rw [← hs]; exact ν.measure_compl_support
  rw [show 40*(Real.logb 2 t)^2 = 8*W by unfold W; ring,abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    apply grid_shift (C.closed_cloud hc) hc ha hb hx hy ht hw J hJ
    filter_upwards [hz] with z h
    obtain ⟨j,hj',hd⟩ := hj _ h
    exact ⟨j,hj',by rw [show t*X z - t*z.2 - j = t*z.1-j by unfold X;ring]; exact hd⟩
  · rw [sub_le_iff_le_add']
    apply grid_shift hc (C.closed_cloud hc) hb ha hy hx ht hw (J.image Neg.neg)
      ((Nat.cast_le.mpr Finset.card_image_le).trans hJ)
    filter_upwards [hz] with z h
    obtain ⟨j,hj',hd⟩ := hj _ h
    exact ⟨-j,Finset.mem_image.mpr ⟨j,hj',rfl⟩,by
      rw [show t*z.2 - t*X z - -j = -(t*z.1-j) by unfold X; ring,abs_neg]; exact hd⟩

theorem information (hc : IsCompact A) (hs : ν.support = A) {a : ℝ}
    (h : HasInformationDimension ν a) : HasInformationDimension C.law a := by
  let z := Real.logb 2
  have ht : Tendsto z atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (Real.log_pos (by norm_num))
  have hlog : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
    exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hb : Tendsto (fun t => (Real.logb 2 40 + 2*Real.logb 2 (z t))/z t) atTop (𝓝 0) := by
    have hh := (ht.const_div_atTop (Real.logb 2 40)).add
      (((hlog.comp ht).div_const (Real.log 2)).const_mul 2)
    convert hh using 1
    · funext t; simp only [Function.comp_apply,Real.logb]; ring
    · simp
  have he : Tendsto (fun t => gridEntropy C.law t / z t - gridEntropy ν t / z t) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
    filter_upwards [eventually_gt_atTop 0,ht.eventually_ge_atTop 1] with t ht' hl
    have hz : 0 < z t := zero_lt_one.trans_le hl
    rw [Real.dist_eq,sub_zero,← sub_div,abs_div,abs_of_pos hz]
    have hd := C.entropy_close hc hs ht' hl
    rw [Real.logb_mul (by norm_num) (pow_ne_zero _ hz.ne'),Real.logb_pow] at hd
    push_cast at hd
    exact div_le_div_of_nonneg_right hd hz.le
  unfold HasInformationDimension at *
  simpa only [z,sub_add_cancel,zero_add] using he.add h

#print axioms Network.Source.Cloud.information
end Network.Source.Cloud
