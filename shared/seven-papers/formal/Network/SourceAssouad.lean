import Network.SourceEntropy

namespace Network

open MeasureTheory Filter Finset
open scoped _root_.Topology

variable {K : Set ℝ} (T : SeparatedPartitions K) {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Cover the actual cells below a parent. Empty labels, including any extra
    labels outside the support, contribute no descendants to this count. -/
theorem assouad_window_bound (hμ : μ Kᶜ = 0) {u : ℝ} (hu : assouadDim K < u) :
    ∃ C : ℝ, ∀ n m, windowEntropy T μ n m ≤ C + (m * windowScaleBits T)*u := by
  classical
  obtain ⟨hu₀,A,hA,hnet⟩ := assouad_cover_above hu
  let D := T.diameter + T.separation
  let B := 3*D/T.separation
  let C := max 1 (A * B^u)
  have hs := T.separation_pos
  have hd := T.diameter_nonneg
  have hl := T.lambda_pos
  have hD : 0 < D := by unfold D; positivity
  have hB : 0 < B := by unfold B; positivity
  have hC : 1 ≤ C := le_max_left _ _
  have hc := zero_lt_one.trans_le hC
  refine ⟨Real.logb 2 C, fun n m => ?_⟩
  let R := D*T.lambda^n
  let r := atomGap T (n+m)/3
  let t := (1/T.lambda)^m
  have ht : 1 ≤ t := one_le_pow₀ ((le_div_iff₀ hl).mpr (by simpa using T.lambda_lt_one.le))
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hr : 0 < r := div_pos (atomGap_pos T _) (by norm_num)
  have hrR : r < R := by
    have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hl.le T.lambda_lt_one.le (Nat.le_add_right n m)) hs.le
    unfold r atomGap R D
    nlinarith [mul_pos hs (pow_pos hl n),mul_nonneg hd (pow_pos hl n).le]
  have hratio : R / r = B * t := by
    unfold R r atomGap B t
    rw [pow_add,div_pow,one_pow]
    field_simp
  have hbig : 1 ≤ C*t^u := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow ht hu₀)
  have hcard (i : Fin (T.size n)) :
      ∃ U : Finset (Fin (T.size (n+m))), (U.card : ℝ) ≤ C*t^u ∧
        ∀ x ∈ K, T.label n x = i → T.label (n+m) x ∈ U := by
    by_cases h : ∃ y ∈ K, T.label n y = i
    · obtain ⟨y,hy,hi⟩ := h
      obtain ⟨W,hW,hcov⟩ := hnet y hy R r hr hrR
      refine ⟨W.image (readAtom T (n+m)),?_,fun x hx he => ?_⟩
      · refine (Nat.cast_le.mpr card_image_le).trans (hW.trans ?_)
        rw [hratio, Real.mul_rpow hB.le ht'.le,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · have hxy : dist x y ≤ R := (T.diam_bound _ x y hx hy (he.trans hi.symm)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs.le) (pow_pos hl _).le)
        obtain ⟨w,hw,hw'⟩ := hcov x ⟨hx,hxy⟩
        refine mem_image.mpr ⟨w,hw,readAtom_correct T hx ?_⟩
        rw [dist_comm]
        exact hw'.trans_lt (by unfold r; linarith [atomGap_pos T (n+m)])
    · exact ⟨∅,by simp only [card_empty,Nat.cast_zero]; exact zero_le_one.trans hbig,
        fun x hx he => (h ⟨x,hx,he⟩).elim⟩
  have h := Source.entropy_overlap (mem_ae_iff.mpr hμ : ∀ᵐ x ∂μ, x ∈ K)
    (T.measurable_label (n+m)) (T.measurable_label n) hbig hcard
  have he : Real.logb 2 (C*t^u) = Real.logb 2 C + (m * windowScaleBits T)*u := by
    rw [Real.logb_mul hc.ne' (by positivity), Real.logb_rpow_eq_mul_logb_of_pos ht']
    unfold t windowScaleBits
    rw [Real.logb_pow,mul_comm u]
  rw [← he]
  unfold windowEntropy partitionEntropy shannonBits Real.logb
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr h) (Real.log_pos (by norm_num)).le

theorem sliding_le_assouad (hμ : μ Kᶜ = 0) :
    slidingDimension T μ hμ ≤ assouadDim K := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro u hu
  obtain ⟨C,hC⟩ := assouad_window_bound T hμ hu
  have hw := windowScaleBits_pos T
  have ht : Tendsto (fun m : ℕ => (m : ℝ)*windowScaleBits T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hw
  have hb := (ht.const_div_atTop C).add_const u
  rw [zero_add] at hb
  apply le_of_tendsto_of_tendsto (slidingDimension_tendsto T μ hμ) hb
  filter_upwards [ht.eventually_gt_atTop 0] with m hm
  rw [div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne',mul_comm u]
  exact ciSup_le fun n => hC n m

#print axioms Network.assouad_window_bound
#print axioms Network.sliding_le_assouad

end Network
