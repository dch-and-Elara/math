import Coarse.Discarded
import ComparisonBound.Physical

namespace Journal.Coarse

open Journal.Gaussian Journal.Comparison Journal.ComparisonBound MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

theorem map_discarded_senderMark (σ a h : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) :
    ((law σ p c).restrict (discarded d a h)).map senderMark =
      (senderLaw σ p).restrict (discardedMark d a h) := by
  rw [discarded_eq_preimage, ← Measure.restrict_map measurable_senderMark (measurableSet_discardedMark a h),
    law_map_senderMark σ p hc]

theorem integral_discarded_senderMark (σ a h : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) {f : SenderMark d → ℝ} (hf : Measurable f) :
    (∫ s in discarded d a h, f (senderMark s) ∂law σ p c) =
      ∫ m in discardedMark d a h, f m ∂senderLaw σ p := by
  rw [← map_discarded_senderMark σ a h p hc,
    integral_map measurable_senderMark.aemeasurable hf.aestronglyMeasurable]

theorem map_discarded_senderNoise (σ a h : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) :
    ((law σ p c).restrict (discarded d a h)).map (senderNoise c) =
      ((senderLaw σ p).restrict (discardedMark d a h)).prod (sourceLaw d 1) := by
  have he : discarded d a h = senderNoise c ⁻¹' (discardedMark d a h ×ˢ (univ : Set (Signal d))) := by
    rw [discarded_eq_preimage]
    ext s
    simp [senderNoise]
  rw [he, ← Measure.restrict_map (measurable_senderNoise hc)
      ((measurableSet_discardedMark a h).prod MeasurableSet.univ),
    law_map_senderNoise σ p hc, Measure.restrict_prod_eq_prod_univ]

theorem integral_discarded_senderNoise (σ a h : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c)
    {f : SenderMark d × Signal d → ℝ} (hf : Measurable f) :
    (∫ s in discarded d a h, f (senderNoise c s) ∂law σ p c) =
      ∫ z, f z ∂((senderLaw σ p).restrict (discardedMark d a h)).prod (sourceLaw d 1) := by
  rw [← map_discarded_senderNoise σ a h p hc,
    integral_map (measurable_senderNoise hc).aemeasurable hf.aestronglyMeasurable]

theorem sender_memLp_source (σ : ℝ) (p : NonSignalingPolicy d) :
    MemLp (Prod.fst : SenderMark d → Signal d) 2 (senderLaw σ p) := by
  have hx := source_memLp_two d σ
  rw [← senderLaw_map_source σ p] at hx
  exact hx.comp_of_map measurable_fst.aemeasurable

private theorem envelope_mean (B β : ℝ) (u : Signal d) :
    (∫ n, receiverEnvelope B β u n ∂sourceLaw d 1) =
      2 * ‖u‖ ^ 2 + capLinear d B * ‖u‖ + capConstant d B β := by
  unfold receiverEnvelope capLinear capConstant
  rw [integral_add (integrable_const _) ((source_square_integrable d 1).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  change _ = 2 * ‖u‖ ^ 2 + 2 * (B + 1 + noiseSquare d) * ‖u‖ + _
  unfold noiseSquare
  ring

private theorem clipped_correction_ae_le (σ a β h B : ℝ) (p : NonSignalingPolicy d)
    (hB₀ : 0 ≤ B) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hB : ∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B) :
    ∀ᵐ s ∂(clippedLaw σ a h p).restrict (discarded d a h),
      |discardedCorrection a β s| ≤ receiverEnvelope B β (a • s.1.1)
        (noise (shiftedAction a (clippedShift a h)) s) := by
  let c := shiftedAction a (clippedShift (d := d) a h)
  have hac : law σ p c ≪ staticLaw σ p := withDensity_absolutelyContinuous _ _
  filter_upwards [ae_restrict_of_ae (hac.ae_le hB), ae_restrict_mem (measurableSet_discarded (d := d) a h)]
    with s hcap hs
  let n := noise c s
  let u := a • s.1.1
  have hbad : ¬ ‖s.2.1 - a • s.1.1‖ ≤ h := not_le_of_gt ((mem_discarded_iff a h s).mp hs)
  have ha : c (senderMark s) = u := by simp [c, u, shiftedAction, affineAction, clippedShift, senderMark, hbad]
  have hy : s.1.2 = u + n := by dsimp [n]; unfold noise; rw [ha]; abel
  have hz : zeroResidual a β s = (1 - β) • u - β • n := by
    change u - β • s.1.2 = _
    rw [hy]
    simp only [sub_smul, one_smul, smul_add]
    abel
  have hr : receiverOffset β s = (s.2.2 - s.1.2) + zeroResidual a β s + n := by
    unfold receiverOffset zeroResidual
    change s.2.2 - β • s.1.2 = (s.2.2 - s.1.2) + (u - β • s.1.2) + n
    rw [hy]
    abel
  unfold discardedCorrection
  rw [hr, hz]
  exact receiver_correction_pointwise B β hB₀ hb hb' u n _ hcap

set_option maxHeartbeats 700000 in
/-- Conditional sender-noise factorization turns the receiver-cap estimate
into a bound involving only the discarded sender data. -/
theorem discarded_correction_abs_integral_le (σ a β h B : ℝ) (p : NonSignalingPolicy d)
    (hB₀ : 0 ≤ B) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hB : ∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B) :
    (∫ s in discarded d a h, |discardedCorrection a β s| ∂clippedLaw σ a h p) ≤
      ∫ m in discardedMark d a h,
        (2 * ‖a • m.1‖ ^ 2 + capLinear d B * ‖a • m.1‖ + capConstant d B β) ∂senderLaw σ p := by
  let c := shiftedAction a (clippedShift (d := d) a h)
  let μ := (law σ p c).restrict (discarded d a h)
  let ν := (senderLaw σ p).restrict (discardedMark d a h)
  let F : SenderMark d × Signal d → ℝ := fun z => receiverEnvelope B β (a • z.1.1) z.2
  have hc : Measurable c := measurable_shiftedAction a (measurable_clippedShift a h)
  have hFm : Measurable F := by unfold F receiverEnvelope; fun_prop
  have hx : MemLp (fun m : SenderMark d => a • m.1) 2 (senderLaw σ p) :=
    (sender_memLp_source σ p).const_smul a
  have hx₂ : Integrable (fun m : SenderMark d => ‖a • m.1‖ ^ 2) ν :=
    (hx.integrable_norm_pow (by decide)).restrict
  have hx₁ : Integrable (fun m : SenderMark d => ‖a • m.1‖) ν := (hx.integrable (by norm_num)).norm.restrict
  have hA : Integrable (fun m : SenderMark d => 2 * ‖a • m.1‖ ^ 2 +
      2 * (B + 1) * ‖a • m.1‖ + 2 * β * B) ν :=
    ((hx₂.const_mul 2).add (hx₁.const_mul (2 * (B + 1)))).add (integrable_const _)
  have hK : Integrable (fun m : SenderMark d => 2 * ‖a • m.1‖ + 2 * β ^ 2 + 2 * β * (B + 1)) ν :=
    ((hx₁.const_mul 2).add (integrable_const _)).add (integrable_const _)
  have hF : Integrable F (ν.prod (sourceLaw d 1)) :=
    (hA.comp_fst _).add (hK.mul_prod (source_square_integrable d 1))
  have hi : Integrable (fun s => F (senderNoise c s)) μ := by
    rw [← map_discarded_senderNoise σ a h p hc] at hF
    exact (integrable_map_measure hFm.aestronglyMeasurable (measurable_senderNoise hc).aemeasurable).1 hF
  have hle : ∀ᵐ s ∂μ, |discardedCorrection a β s| ≤ F (senderNoise c s) :=
    clipped_correction_ae_le σ a β h B p hB₀ hb hb' hB
  have hM : Measurable (discardedCorrection (d := d) a β) := by unfold discardedCorrection; fun_prop
  have hAbs : Integrable (fun s => |discardedCorrection a β s|) μ :=
    hi.mono' (by simpa only [Real.norm_eq_abs] using hM.norm.aestronglyMeasurable (μ := μ)) (by simpa only [Real.norm_eq_abs, abs_abs] using hle)
  calc
    _ ≤ ∫ s, F (senderNoise c s) ∂μ := integral_mono_ae hAbs hi hle
    _ = ∫ z, F z ∂ν.prod (sourceLaw d 1) := integral_discarded_senderNoise σ a h p hc hFm
    _ = _ := by
      rw [integral_prod _ hF]
      exact integral_congr_ae (ae_of_all _ fun m => envelope_mean B β (a • m.1))

set_option maxHeartbeats 450000 in
theorem discarded_correction_integral_lower (σ a β h B : ℝ) (p : NonSignalingPolicy d)
    (hB₀ : 0 ≤ B) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hB : ∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B) :
    -(∫ m in discardedMark d a h,
        (2 * ‖a • m.1‖ ^ 2 + capLinear d B * ‖a • m.1‖ + capConstant d B β) ∂senderLaw σ p) ≤
      ∫ s in discarded d a h, discardedCorrection a β s ∂clippedLaw σ a h p := by
  have hAbs := discarded_correction_abs_integral_le σ a β h B p hB₀ hb hb' hB
  have h' := norm_integral_le_integral_norm (μ := (clippedLaw σ a h p).restrict (discarded d a h))
    (discardedCorrection a β)
  simp only [Real.norm_eq_abs] at h'
  exact (abs_le.mp (h'.trans hAbs)).1

#print axioms map_discarded_senderNoise
#print axioms discarded_correction_abs_integral_le
#print axioms discarded_correction_integral_lower

end Journal.Coarse
