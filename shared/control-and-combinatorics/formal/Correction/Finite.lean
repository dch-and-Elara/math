import Correction.Likelihood
import Coarse.Estimate

namespace Journal.Correction

open Journal.Gaussian Journal.Comparison Journal.ComparisonBound Journal.Coarse MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

private theorem norm_add_sq_le (x y : Signal d) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  calc
    _ ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
    _ ≤ _ := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem receiverOffset_sample_bound (B β : ℝ) (hb : |1 - β| ≤ 1)
    (u n W : Signal d) (hW : ‖W‖ ≤ B) :
    ‖W + (1 - β) • (u + n)‖ ^ 2 ≤ 2 * B ^ 2 + 4 * ‖u‖ ^ 2 + 4 * ‖n‖ ^ 2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg W) hW 2
  have h₂ : ‖(1 - β) • (u + n)‖ ≤ ‖u + n‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (one_mul _)
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  linarith only [norm_add_sq_le W ((1 - β) • (u + n)), norm_add_sq_le u n, h₁, h₃]

private theorem sample_bound_mul (B : ℝ) (u n : Signal d) :
    (2 * B ^ 2 + 4 * ‖u‖ ^ 2 + 4 * ‖n‖ ^ 2) * (1 + ‖n‖ ^ 2) ≤
      8 * (B ^ 2 + ‖u‖ ^ 2 + 1) * (1 + ‖n‖ ^ 4) := by
  let q := ‖n‖ ^ 2
  have h₁ : 1 + q ≤ 2 * (1 + q ^ 2) := by nlinarith [sq_nonneg (q - 1 / 2)]
  have h₂ : q * (1 + q) ≤ 2 * (1 + q ^ 2) := by nlinarith [sq_nonneg (q - 1 / 2)]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * B ^ 2 + 4 * ‖u‖ ^ 2 by positivity)
  rw [← pow_mul] at h₃ h₂
  norm_num at h₃ h₂
  change (2 * B ^ 2 + 4 * ‖u‖ ^ 2 + 4 * q) * (1 + q) ≤ _
  have hp : 0 ≤ B ^ 2 * (1 + ‖n‖ ^ 4) := by positivity
  linarith only [h₃, h₂, hp]

private theorem noise_four_integrable (d : ℕ) :
    Integrable (fun n : Signal d => 1 + ‖n‖ ^ 4) (sourceLaw d 1) := by
  let := sourceLaw_isGaussian d 1
  have hp : MemLp (id : Signal d → Signal d) 4 (sourceLaw d 1) :=
    ProbabilityTheory.IsGaussian.memLp_id _ _ (by simp)
  exact (integrable_const 1).add (hp.integrable_norm_pow (by decide))

noncomputable def weightedSenderSquare (σ a h : ℝ) (p : NonSignalingPolicy d) : ℝ :=
  ∫ m, ‖m.1‖ ^ 2 * ‖clippedShift a h m‖ ^ 2 ∂senderLaw σ p

theorem weightedSenderSquare_integrable (σ a h : ℝ) (p : NonSignalingPolicy d) (hh : 0 ≤ h) :
    Integrable (fun m => ‖m.1‖ ^ 2 * ‖clippedShift a h m‖ ^ 2) (senderLaw σ p) := by
  have hx : Integrable (fun m : SenderMark d => ‖m.1‖ ^ 2) (senderLaw σ p) :=
    (sender_memLp_source σ p).integrable_norm_pow (by decide)
  refine (hx.const_mul (h ^ 2)).mono' (by fun_prop) (ae_of_all _ fun m => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm (h ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (clippedShift_norm_le a h hh m) _) (sq_nonneg _)

private theorem affine_shift_cap_ae (σ a β B : ℝ) (p : NonSignalingPolicy d)
    (hb : |1 - β| ≤ 1) (hB : ∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B) :
    ∀ᵐ s ∂law σ p (affineAction a), ‖receiverOffset β s‖ ^ 2 ≤
      2 * B ^ 2 + 4 * ‖a • s.1.1‖ ^ 2 + 4 * ‖noise (affineAction a) s‖ ^ 2 := by
  have hac : law σ p (affineAction a) ≪ staticLaw σ p := withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le hB] with s hs
  have hr : receiverOffset β s = (s.2.2 - s.1.2) + (1 - β) • (a • s.1.1 + noise (affineAction a) s) := by
    simp only [receiverOffset, noise, affineAction, senderMark, sub_smul, one_smul, smul_add, smul_sub]
    abel
  rw [hr]
  exact receiverOffset_sample_bound B β hb _ _ _ hs

set_option maxHeartbeats 750000 in
/-- Weighted reverse comparison for the global receiver square. The price
of reference reweighting is a sender-only second moment. -/
theorem reference_receiverOffset_sq_le_clipped (σ a β h B : ℝ) (p : NonSignalingPolicy d)
    (hh : 0 ≤ h) (hb : |1 - β| ≤ 1)
    (hB : ∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B) :
    (∫ s, ‖receiverOffset β s‖ ^ 2 ∂law σ p (affineAction a)) ≤
      Real.exp 2 * (∫ s, ‖receiverOffset β s‖ ^ 2 ∂clippedLaw σ a h p) +
        8 * fourthMoment d * ((B ^ 2 + 1) * keptSenderSquare σ a h p + a ^ 2 * weightedSenderSquare σ a h p) := by
  let δ := clippedShift (d := d) a h
  let μ := law σ p (affineAction a)
  let ν := clippedLaw σ a h p
  let F : Transcript d → ℝ := fun s => ‖receiverOffset β s‖ ^ 2
  let W : Transcript d → ℝ := fun s => displacementWeight (noise (affineAction a) s) (δ (senderMark s))
  let G : SenderMark d → ℝ := fun m => (B ^ 2 + ‖a • m.1‖ ^ 2 + 1) * ‖δ m‖ ^ 2
  let Q : Signal d → ℝ := fun n => 1 + ‖n‖ ^ 4
  let H : SenderMark d × Signal d → ℝ := fun z => 8 * (G z.1 * Q z.2)
  have hδ : Measurable δ := measurable_clippedShift a h
  have hF : Measurable F := by unfold F; fun_prop
  have hpos (s : Transcript d) : 0 ≤ F s := sq_nonneg _
  obtain ⟨hr,hr₀⟩ := receiverOffset_moments_of_static_bound σ a β h B p hh hB
  have hI : Integrable F μ := hr₀.integrable_norm_pow (by decide)
  have hI' : Integrable F ν := hr.integrable_norm_pow (by decide)
  have hδ₂ : Integrable (fun m => ‖δ m‖ ^ 2) (senderLaw σ p) :=
    (law_memLp_clippedShift σ a h p hh).integrable_norm_pow (by decide)
  have hX₂ := weightedSenderSquare_integrable σ a h p hh
  have hG_eq (m : SenderMark d) : G m = (B ^ 2 + 1) * ‖δ m‖ ^ 2 +
      a ^ 2 * (‖m.1‖ ^ 2 * ‖δ m‖ ^ 2) := by
    unfold G
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hG : Integrable G (senderLaw σ p) := by
    exact (Integrable.congr ((hδ₂.const_mul (B ^ 2 + 1)).add (hX₂.const_mul (a ^ 2)))
      (ae_of_all _ fun m => (hG_eq m).symm))
  have hH : Integrable H ((senderLaw σ p).prod (sourceLaw d 1)) :=
    (hG.mul_prod (noise_four_integrable d)).const_mul 8
  have hHm : Measurable H := by unfold H G Q; fun_prop
  have hHm₀ (z : SenderMark d × Signal d) : 0 ≤ H z := by unfold H G Q; positivity
  have hHμ : Integrable (fun s => H (senderNoise (affineAction a) s)) μ := by
    rw [← law_map_senderNoise σ p (measurable_affineAction a)] at hH
    exact (integrable_map_measure hHm.aestronglyMeasurable
      (measurable_senderNoise (measurable_affineAction a)).aemeasurable).1 hH
  have hle : ∀ᵐ s ∂μ, W s * F s ≤ H (senderNoise (affineAction a) s) := by
    filter_upwards [affine_shift_cap_ae σ a β B p hb hB] with s hs
    let n := noise (affineAction a) s
    let u := a • s.1.1
    let v := δ (senderMark s)
    change ((1 + ‖n‖ ^ 2) * ‖v‖ ^ 2) * F s ≤
      8 * (((B ^ 2 + ‖u‖ ^ 2 + 1) * ‖v‖ ^ 2) * (1 + ‖n‖ ^ 4))
    have h := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1 + ‖n‖ ^ 2)).trans (sample_bound_mul B u n))
      (sq_nonneg ‖v‖)
    linarith only [h]
  have hprod : (∫ s, H (senderNoise (affineAction a) s) ∂μ) =
      8 * fourthMoment d * ((B ^ 2 + 1) * keptSenderSquare σ a h p + a ^ 2 * weightedSenderSquare σ a h p) := by
    rw [law_integral_senderNoise σ p (measurable_affineAction a) hHm]
    unfold H
    rw [integral_const_mul, integral_prod_mul]
    simp_rw [hG_eq]
    rw [integral_add (hδ₂.const_mul _) (hX₂.const_mul _), integral_const_mul, integral_const_mul]
    change 8 * (_ * fourthMoment d) = _
    unfold keptSenderSquare weightedSenderSquare δ
    ring
  have hlin := reference_lintegral_le σ a p hδ (ENNReal.measurable_ofReal.comp hF)
  have hlin' : (∫⁻ s, ENNReal.ofReal (F s) ∂μ) ≤
      ENNReal.ofReal (Real.exp 2) * (∫⁻ s, ENNReal.ofReal (F s) ∂ν) +
        ∫⁻ s, ENNReal.ofReal (H (senderNoise (affineAction a) s)) ∂μ := by
    refine hlin.trans (add_le_add le_rfl (lintegral_mono_ae ?_))
    filter_upwards [hle] with s hs
    change ENNReal.ofReal (W s) * ENNReal.ofReal (F s) ≤ _
    rw [← ENNReal.ofReal_mul (show 0 ≤ W s by unfold W displacementWeight; positivity)]
    exact ENNReal.ofReal_le_ofReal hs
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hpos),
    ← ofReal_integral_eq_lintegral_ofReal hI' (ae_of_all _ hpos),
    ← ofReal_integral_eq_lintegral_ofReal hHμ (ae_of_all _ fun s => hHm₀ _),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (integral_nonneg hpos))
      (integral_nonneg fun s => hHm₀ (senderNoise (affineAction a) s))] at hlin'
  have hnonneg : 0 ≤ Real.exp 2 * (∫ s, F s ∂ν) + ∫ s, H (senderNoise (affineAction a) s) ∂μ :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le (integral_nonneg hpos)) (integral_nonneg fun _ => hHm₀ _)
  rw [← hprod]
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hlin'

private theorem restrict_discarded_clippedLaw (σ a h : ℝ) (p : NonSignalingPolicy d) :
    (clippedLaw σ a h p).restrict (discarded d a h) =
      (law σ p (affineAction a)).restrict (discarded d a h) := by
  unfold clippedLaw law
  rw [restrict_withDensity (measurableSet_discarded a h), restrict_withDensity (measurableSet_discarded a h)]
  apply withDensity_congr_ae
  change ∀ᵐ s ∂(staticLaw σ p).restrict (discarded d a h),
    noiseLikelihood (noise (shiftedAction a (clippedShift a h)) s) = noiseLikelihood (noise (affineAction a) s)
  filter_upwards [ae_restrict_mem (measurableSet_discarded (d := d) a h)] with s hs
  have hn := not_le_of_gt ((mem_discarded_iff a h s).mp hs)
  simp [noise, shiftedAction, clippedShift, senderMark, hn]

private theorem discarded_offset_le (σ a β h B : ℝ) (p : NonSignalingPolicy d)
    (hb : |1 - β| ≤ 1) (hB : ∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B)
    (hr : MemLp (receiverOffset β) 2 (law σ p (affineAction a))) :
    (∫ s in discarded d a h, ‖receiverOffset β s‖ ^ 2 ∂clippedLaw σ a h p) ≤
      (2 * B ^ 2 + 4 * noiseSquare d) * (actualLaw σ p).real (discarded d a h) +
        4 * a ^ 2 * discardedSourceSquare σ a h p := by
  let μ := law σ p (affineAction a)
  let D := discarded d a h
  let Dm := discardedMark d a h
  let ν := (senderLaw σ p).restrict Dm
  let P := ν.prod (sourceLaw d 1)
  let H : SenderMark d × Signal d → ℝ := fun z => 2 * B ^ 2 + 4 * ‖a • z.1.1‖ ^ 2 + 4 * ‖z.2‖ ^ 2
  have hHm : Measurable H := by unfold H; fun_prop
  have hX : Integrable (fun m : SenderMark d => ‖m.1‖ ^ 2) ν := by
    exact ((sender_memLp_source σ p).integrable_norm_pow (by decide)).restrict
  have hU : Integrable (fun z : SenderMark d × Signal d => ‖a • z.1.1‖ ^ 2) P := by
    have hU : Integrable (fun m : SenderMark d => ‖a • m.1‖ ^ 2) ν :=
      (((sender_memLp_source σ p).const_smul a).integrable_norm_pow (by decide)).restrict
    exact hU.comp_fst _
  have hN : Integrable (fun z : SenderMark d × Signal d => ‖z.2‖ ^ 2) P :=
    (source_square_integrable d 1).comp_snd _
  have hH : Integrable H P := ((integrable_const _).add (hU.const_mul 4)).add (hN.const_mul 4)
  have hIm : Integrable (fun s => H (senderNoise (affineAction a) s)) (μ.restrict D) := by
    change Integrable H (((senderLaw σ p).restrict (discardedMark d a h)).prod (sourceLaw d 1)) at hH
    rw [← map_discarded_senderNoise σ a h p (measurable_affineAction a)] at hH
    exact (integrable_map_measure hHm.aestronglyMeasurable
      (measurable_senderNoise (measurable_affineAction a)).aemeasurable).1 hH
  have hXμ := integral_discarded_senderMark σ a h p measurable_snd
    (f := fun m => ‖m.1‖ ^ 2) (by fun_prop)
  rw [law_actual σ p] at hXμ
  have hMass : ν.real univ = (actualLaw σ p).real D := by
    dsimp [ν, Dm, D]
    rw [MeasureTheory.measureReal_restrict_apply_univ, Measure.real, Measure.real, ← law_actual σ p,
      discarded_eq_preimage, ← Measure.map_apply measurable_senderMark (measurableSet_discardedMark a h),
      law_map_senderMark σ p measurable_snd]
  rw [restrict_discarded_clippedLaw σ a h p]
  calc
    _ ≤ ∫ s in D, H (senderNoise (affineAction a) s) ∂μ :=
      integral_mono_ae ((hr.integrable_norm_pow (by decide)).restrict) hIm
        (ae_restrict_of_ae (affine_shift_cap_ae σ a β B p hb hB))
    _ = ∫ z, H z ∂P := integral_discarded_senderNoise σ a h p (measurable_affineAction a) hHm
    _ = _ := by
      rw [integral_prod H hH]
      have he (m : SenderMark d) : (∫ n, H (m,n) ∂sourceLaw d 1) =
          (2 * B ^ 2 + 4 * noiseSquare d) + (4 * a ^ 2) * ‖m.1‖ ^ 2 := by
        dsimp only [H, noiseSquare]
        rw [integral_add (integrable_const _) ((source_square_integrable d 1).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      simp_rw [he]
      rw [integral_add (integrable_const _) (hX.const_mul _), integral_const, smul_eq_mul,
        integral_const_mul, hMass, ← hXμ]
      change _ = (2 * B ^ 2 + 4 * noiseSquare d) * (actualLaw σ p).real D +
        4 * a ^ 2 * ∫ s in D, ‖s.1.1‖ ^ 2 ∂actualLaw σ p
      rw [mul_comm ((actualLaw σ p).real D)]
      rfl

private theorem retained_offset_le (σ a β h B : ℝ) (p : NonSignalingPolicy d)
    (hh : 0 ≤ h) (hb : |1 - β| ≤ 1) (hB : ∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B) :
    (∫ s in retained a h, ‖receiverOffset β s‖ ^ 2 ∂clippedLaw σ a h p) ≤
      2 * keptTrackingSquare σ a β h p + 2 * keptSenderSquare σ a h p := by
  let c := shiftedAction a (clippedShift (d := d) a h)
  let μ := law σ p c
  let δ := clippedShift (d := d) a h
  let A := retained (d := d) a h
  have hc : Measurable c := measurable_shiftedAction a (measurable_clippedShift a h)
  obtain ⟨hr,_⟩ := receiverOffset_moments_of_static_bound σ a β h B p hh hB
  have hδ := law_memLp_clippedShift σ a h p hh
  have hS : Integrable (fun s => ‖centeredOffset β δ s‖ ^ 2) μ :=
    (law_memLp_centeredOffset σ β p hc hδ hr).integrable_norm_pow (by decide)
  have hδ₂ : Integrable (fun s => ‖δ (senderMark s)‖ ^ 2) μ :=
    (law_memLp_sender σ p hc hδ).integrable_norm_pow (by decide)
  have hr₂ : Integrable (fun s => ‖receiverOffset β s‖ ^ 2) μ := hr.integrable_norm_pow (by decide)
  have hp (s : Transcript d) : ‖receiverOffset β s‖ ^ 2 ≤
      2 * ‖centeredOffset β δ s‖ ^ 2 + 2 * ‖δ (senderMark s)‖ ^ 2 := by
    have he : receiverOffset β s = centeredOffset β δ s + (1 - β) • δ (senderMark s) := by
      simp only [centeredOffset, sub_add_cancel]
    have h := norm_add_sq_le (centeredOffset β δ s) ((1 - β) • δ (senderMark s))
    rw [← he, norm_smul, Real.norm_eq_abs] at h
    have hδ' : |1 - β| * ‖δ (senderMark s)‖ ≤ ‖δ (senderMark s)‖ :=
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (one_mul _)
    linarith only [h, pow_le_pow_left₀ (by positivity : 0 ≤ |1 - β| * ‖δ (senderMark s)‖) hδ' 2]
  have h₁ := integral_mono (μ := μ.restrict A) hr₂.restrict ((hS.const_mul 2).add (hδ₂.const_mul 2)).restrict hp
  simp only [Pi.add_apply] at h₁
  rw [integral_add (hS.const_mul 2).restrict (hδ₂.const_mul 2).restrict,
    integral_const_mul, integral_const_mul] at h₁
  have hm := setIntegral_le_integral (s := A) hδ₂ (ae_of_all _ fun _ => sq_nonneg _)
  have he : (∫ s, ‖δ (senderMark s)‖ ^ 2 ∂μ) = keptSenderSquare σ a h p := by
    have hf : Measurable (fun m => ‖δ m‖ ^ 2) := by unfold δ; fun_prop
    rw [keptSenderSquare, ← law_map_senderMark σ p hc,
      integral_map measurable_senderMark.aemeasurable hf.aestronglyMeasurable]
  rw [he] at hm
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by norm_num)))

set_option maxHeartbeats 700000 in
/-- The whole clipped-law receiver square uses the retained tracking budget
and the discarded sender probability and source second moment. -/
theorem clipped_receiverOffset_sq_le (σ a β h B : ℝ) (p : NonSignalingPolicy d)
    (hh : 0 ≤ h) (hb : |1 - β| ≤ 1)
    (hB : ∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B) :
    (∫ s, ‖receiverOffset β s‖ ^ 2 ∂clippedLaw σ a h p) ≤
      2 * keptTrackingSquare σ a β h p + 2 * keptSenderSquare σ a h p +
      (2 * B ^ 2 + 4 * noiseSquare d) * (actualLaw σ p).real (discarded d a h) +
        4 * a ^ 2 * discardedSourceSquare σ a h p := by
  obtain ⟨hr,hr₀⟩ := receiverOffset_moments_of_static_bound σ a β h B p hh hB
  have hi : Integrable (fun s => ‖receiverOffset β s‖ ^ 2) (clippedLaw σ a h p) :=
    hr.integrable_norm_pow (by decide)
  have hk := retained_offset_le σ a β h B p hh hb hB
  have hd := discarded_offset_le σ a β h B p hb hB hr₀
  rw [← integral_add_compl (measurableSet_retained a h) hi]
  change (∫ s in retained a h, ‖receiverOffset β s‖ ^ 2 ∂clippedLaw σ a h p) +
    (∫ s in discarded d a h, ‖receiverOffset β s‖ ^ 2 ∂clippedLaw σ a h p) ≤ _
  linarith only [hk, hd]

#print axioms reference_receiverOffset_sq_le_clipped
#print axioms clipped_receiverOffset_sq_le

end Journal.Correction
