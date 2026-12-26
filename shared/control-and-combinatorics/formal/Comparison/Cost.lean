import Comparison.Cross
import LinearControl.Physical

namespace Journal.Comparison

open Journal.Gaussian Journal.Posterior MeasureTheory
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

noncomputable def affinePolicy (d : ℕ) (a b : ℝ) : DeterministicPolicy d where
  sender x := a • x
  receiver y := b • y
  sender_measurable := by fun_prop
  receiver_measurable := by fun_prop

noncomputable def referenceCost (d : ℕ) (σ t a b : ℝ) : ℝ :=
  ∫ z : Signal d × Signal d, affineSampleCost t a b z.1 z.2 ∂(sourceLaw d σ).prod (sourceLaw d 1)

private theorem affineSampleCost_integrable (d : ℕ) (σ t a b : ℝ) :
    Integrable (fun z : Signal d × Signal d => affineSampleCost t a b z.1 z.2)
      ((sourceLaw d σ).prod (sourceLaw d 1)) := by
  have hx : MemLp (Prod.fst : Signal d × Signal d → Signal d) 2
      ((sourceLaw d σ).prod (sourceLaw d 1)) := (source_memLp_two d σ).comp_fst _
  have hn : MemLp (Prod.snd : Signal d × Signal d → Signal d) 2
      ((sourceLaw d σ).prod (sourceLaw d 1)) := (source_memLp_two d 1).comp_snd _
  exact (( (hx.const_smul a).sub hx).integrable_norm_pow (by decide) |>.const_mul t).add
    ((((hx.const_smul a).const_smul (1 - b)).sub (hn.const_smul b)).integrable_norm_pow (by decide))

/-- The baseline is the physical cost of the deterministic scalar affine policy. -/
theorem referenceCost_eq_policyCost (d : ℕ) (σ t a b : ℝ) (ht : 0 ≤ t) :
    referenceCost d σ t a b = (policyCost σ t (affinePolicy d a b).toNonSignaling).toReal := by
  have hi := affineSampleCost_integrable d σ t a b
  have hn (z : Signal d × Signal d) : 0 ≤ affineSampleCost t a b z.1 z.2 :=
    add_nonneg (mul_nonneg ht (sq_nonneg _)) (sq_nonneg _)
  have hp : policyCost σ t (affinePolicy d a b).toNonSignaling =
      ENNReal.ofReal (referenceCost d σ t a b) := by
    unfold policyCost referenceCost
    rw [Journal.LinearControl.deterministic_noise_lintegral _ _ (by fun_prop),
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
      lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun x => lintegral_congr fun n => ?_
    rw [← ENNReal.ofReal_mul ht,
      ← ENNReal.ofReal_add (mul_nonneg ht (sq_nonneg _)) (sq_nonneg _)]
    congr 1
    have h : a • x - b • (n + a • x) = (1 - b) • (a • x) - b • n := by
      simp only [smul_add, sub_smul, one_smul]
      abel
    simp only [affinePolicy, affineSampleCost, h]
  have hnonneg : 0 ≤ referenceCost d σ t a b := integral_nonneg hn
  rw [hp, ENNReal.toReal_ofReal hnonneg]

theorem law_integral_affineSampleCost (σ t a b : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) :
    (∫ s, affineSampleCost t a b s.1.1 (noise c s) ∂law σ p c) = referenceCost d σ t a b := by
  let g : Signal d × Signal d → ℝ := fun z => affineSampleCost t a b z.1 z.2
  let F : SenderMark d × Signal d → Signal d × Signal d := Prod.map Prod.fst id
  have hg : Measurable g := by unfold g affineSampleCost; fun_prop
  have hF : Measurable F := measurable_fst.prodMap measurable_id
  have hmap : ((senderLaw σ p).prod (sourceLaw d 1)).map F =
      (sourceLaw d σ).prod (sourceLaw d 1) := by
    rw [show F = Prod.map Prod.fst id from rfl,
      ← Measure.map_prod_map _ _ measurable_fst measurable_id,
      senderLaw_map_source, Measure.map_id]
  change (∫ s, (g ∘ F) (senderNoise c s) ∂law σ p c) = _
  rw [law_integral_senderNoise σ p hc (hg.comp hF)]
  have he := integral_map (μ := (senderLaw σ p).prod (sourceLaw d 1))
    hF.aemeasurable hg.aestronglyMeasurable
  rw [hmap] at he
  exact he.symm

theorem law_memLp_noiseResidual (σ a b : ℝ) (p : NonSignalingPolicy d)
    {δ : SenderMark d → Signal d} (hδ : Measurable δ) :
    MemLp (noiseResidual a b δ) 2 (law σ p (shiftedAction a δ)) :=
  let hc := measurable_shiftedAction a hδ
  (((law_memLp_source σ p hc).const_smul a).const_smul (1 - b)).sub
    ((law_memLp_noise σ p hc).const_smul b)

theorem law_memLp_centeredOffset (σ b : ℝ) (p : NonSignalingPolicy d)
    {c δ : SenderMark d → Signal d} (hc : Measurable c) (hδ₂ : MemLp δ 2 (senderLaw σ p))
    (hr : MemLp (receiverOffset b) 2 (law σ p c)) :
    MemLp (centeredOffset b δ) 2 (law σ p c) :=
  hr.sub ((law_memLp_sender σ p hc hδ₂).const_smul (1 - b))

theorem law_memLp_zeroResidual (σ a b : ℝ) (p : NonSignalingPolicy d) :
    MemLp (zeroResidual a b) 2 (law σ p (affineAction a)) := by
  have hX := ((law_memLp_source σ p (measurable_affineAction a)).const_smul a).const_smul (1 - b)
  have hN := (law_memLp_noise σ p (measurable_affineAction a)).const_smul b
  convert hX.sub hN using 1
  funext s
  simp only [zeroResidual, noise, affineAction, senderMark, Pi.sub_apply, Pi.smul_apply,
    sub_smul, one_smul, smul_sub]
  abel

noncomputable def comparisonCost (σ t a : ℝ) (p : NonSignalingPolicy d)
    (δ : SenderMark d → Signal d) : ℝ :=
  ∫ s, sampleCost t (shiftedAction a δ) s ∂law σ p (shiftedAction a δ)

theorem integral_retained_sampleCost_eq_actual (σ t a h : ℝ) (p : NonSignalingPolicy d) :
    (∫ s in retained a h, sampleCost t (shiftedAction a (clippedShift a h)) s
      ∂law σ p (shiftedAction a (clippedShift a h))) =
      ∫ s in retained a h, sampleCost t Prod.snd s ∂actualLaw σ p := by
  rw [law_clipped_restrict_retained σ a h p]
  refine setIntegral_congr_fun (measurableSet_retained a h) fun s hs => ?_
  unfold sampleCost
  rw [shiftedAction_clipped_eq_mark a h hs]
  rfl

/-- The physical and comparison costs agree on the retained event. The
change back to the physical law therefore replaces only the discarded cost. -/
theorem actual_cost_eq_comparison_add_tail (σ t a h : ℝ) (p : NonSignalingPolicy d)
    (hactual : Integrable (sampleCost t Prod.snd) (actualLaw σ p))
    (hcomp : Integrable (sampleCost t (shiftedAction a (clippedShift a h)))
      (law σ p (shiftedAction a (clippedShift a h)))) :
    (∫ s, sampleCost t Prod.snd s ∂actualLaw σ p) =
      comparisonCost σ t a p (clippedShift a h) +
        (∫ s in (retained a h)ᶜ, sampleCost t Prod.snd s ∂actualLaw σ p) -
        (∫ s in (retained a h)ᶜ, sampleCost t (shiftedAction a (clippedShift a h)) s
          ∂law σ p (shiftedAction a (clippedShift a h))) := by
  have hA := measurableSet_retained (d := d) a h
  unfold comparisonCost
  rw [← integral_add_compl hA hactual, ← integral_add_compl hA hcomp,
    integral_retained_sampleCost_eq_actual σ t a h p]
  ring

/-- The stationary comparison cost identity with the receiver cross term. -/
theorem comparisonCost_stationary (σ t a b : ℝ) (p : NonSignalingPolicy d)
    (hstat : t * (a - 1) + (1 - b)^2 * a = 0)
    {δ : SenderMark d → Signal d} (hδ : Measurable δ) (hδ₂ : MemLp δ 2 (senderLaw σ p))
    (hr : MemLp (receiverOffset b) 2 (law σ p (shiftedAction a δ))) :
    comparisonCost σ t a p δ - referenceCost d σ t a b =
      t * (∫ m, ‖δ m‖ ^ 2 ∂senderLaw σ p) +
      (∫ s, ‖centeredOffset b δ s‖ ^ 2 ∂law σ p (shiftedAction a δ)) -
      2 * (∫ s, ⟪noiseResidual a b δ s, receiverOffset b s⟫_ℝ ∂law σ p (shiftedAction a δ)) := by
  let c := shiftedAction a δ
  let μ := law σ p c
  have hc := measurable_shiftedAction a hδ
  have hδμ := law_memLp_sender σ p hc hδ₂
  have hZ := law_memLp_noiseResidual σ a b p hδ
  have hs := law_memLp_centeredOffset σ b p hc hδ₂ hr
  have hbase : Integrable (fun s => affineSampleCost t a b s.1.1 (noise c s)) μ := by
    have hx := law_memLp_source σ p hc
    exact ((((hx.const_smul a).sub hx).integrable_norm_pow (by decide)).const_mul t).add
      (hZ.integrable_norm_pow (by decide))
  have hδsq : Integrable (fun s => ‖δ (senderMark s)‖ ^ 2) μ := hδμ.integrable_norm_pow (by decide)
  have hssq : Integrable (fun s => ‖centeredOffset b δ s‖ ^ 2) μ := hs.integrable_norm_pow (by decide)
  have hcross := integrable_inner_of_memLp (measurable_noiseResidual a b hδ)
    (measurable_receiverOffset b) hZ hr
  have hnoise := integrable_inner_of_memLp (measurable_noise hc)
    (hδ.comp measurable_senderMark) (law_memLp_noise σ p hc) hδμ
  have hm : (∫ s, ‖δ (senderMark s)‖ ^ 2 ∂μ) = ∫ m, ‖δ m‖ ^ 2 ∂senderLaw σ p := by
    have hi := integral_map (μ := μ) measurable_senderMark.aemeasurable
      (f := fun m => ‖δ m‖ ^ 2) (by fun_prop)
    rw [law_map_senderMark σ p hc] at hi
    exact hi.symm
  unfold comparisonCost
  simp_rw [sampleCost_stationary t a b hstat δ]
  have h₁ := integral_sub (((hbase.add (hδsq.const_mul t)).add hssq).sub (hcross.const_mul 2))
    (hnoise.const_mul (2 * (1 - b) * b))
  have h₂ := integral_sub ((hbase.add (hδsq.const_mul t)).add hssq) (hcross.const_mul 2)
  have h₃ := integral_add (hbase.add (hδsq.const_mul t)) hssq
  have h₄ := integral_add hbase (hδsq.const_mul t)
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply] at h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, integral_const_mul, integral_const_mul, integral_const_mul,
    law_integral_affineSampleCost σ t a b p hc, hm,
    integral_noise_inner_sender_zero σ p hc hδ hδ₂]
  ring

theorem law_memLp_clippedShift (σ a h : ℝ) (p : NonSignalingPolicy d) (hh : 0 ≤ h) :
    MemLp (clippedShift a h) 2 (senderLaw σ p) := by
  apply MemLp.of_bound (measurable_clippedShift a h).aestronglyMeasurable h
  exact ae_of_all _ fun m => by
    unfold clippedShift
    split_ifs with hm
    · exact hm
    · simpa using hh

theorem law_memLp_receiverOffset_of_observation_bound (σ b B : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c)
    (hc₂ : MemLp c 2 (senderLaw σ p))
    (hB : ∀ᵐ s ∂law σ p c, ‖s.2.2 - s.1.2‖ ≤ B) : MemLp (receiverOffset b) 2 (law σ p c) := by
  let := law_probability σ p hc
  have hY : MemLp (fun s : Transcript d => s.1.2) 2 (law σ p c) := by
    convert (law_memLp_noise σ p hc).add (law_memLp_sender σ p hc hc₂) using 1
    funext s
    simp [noise]
  have hVY : MemLp (fun s : Transcript d => s.2.2 - s.1.2) 2 (law σ p c) :=
    MemLp.of_bound (by fun_prop) B hB
  convert hVY.add (hY.const_smul (1 - b)) using 1
  funext s
  simp only [receiverOffset, Pi.add_apply, sub_smul, one_smul, Pi.sub_apply, Pi.smul_apply]
  abel

set_option maxHeartbeats 600000 in
/-- Subtract the zero-displacement cross term and then center the receiver
offset in the difference. The likelihood ratio acts on the original mark. -/
theorem integral_cross_eq_correction (σ a b : ℝ) (p : NonSignalingPolicy d)
    (hb : b = gain (a * σ)) {δ : SenderMark d → Signal d} (hδ : Measurable δ)
    (hδ₂ : MemLp δ 2 (senderLaw σ p))
    (hr : MemLp (receiverOffset b) 2 (law σ p (shiftedAction a δ)))
    (hr₀ : MemLp (receiverOffset b) 2 (law σ p (affineAction a))) :
    (∫ s, ⟪noiseResidual a b δ s, receiverOffset b s⟫_ℝ ∂law σ p (shiftedAction a δ)) =
      ∫ s, ⟪centeredOffset b δ s, correction a b δ s⟫_ℝ ∂law σ p (shiftedAction a δ) := by
  let μ := law σ p (shiftedAction a δ)
  let μ₀ := law σ p (affineAction a)
  let v : Transcript d → Signal d := fun s => δ (senderMark s)
  let R := receiverOffset (d := d) b
  let S := centeredOffset b δ
  let Z := zeroResidual (d := d) a b
  let Q := noiseResidual a b δ
  let L := ratio a δ
  have hδm := hδ.comp measurable_senderMark
  have hQm := measurable_noiseResidual a b hδ
  have hZm := measurable_zeroResidual (d := d) a b
  have hRm := measurable_receiverOffset (d := d) b
  have hSm := measurable_centeredOffset b hδ
  have hQ := law_memLp_noiseResidual σ a b p hδ
  have hZ := law_memLp_zeroResidual σ a b p
  have hc := measurable_shiftedAction a hδ
  have hc₀ := measurable_affineAction (d := d) a
  have hQv : Integrable (fun s => ⟪Q s, v s⟫_ℝ) μ :=
    integrable_inner_of_memLp hQm hδm hQ (law_memLp_sender σ p hc hδ₂)
  have hZv : Integrable (fun s => ⟪Z s, v s⟫_ℝ) μ₀ :=
    integrable_inner_of_memLp hZm hδm hZ (law_memLp_sender σ p hc₀ hδ₂)
  have hQS : Integrable (fun s => ⟪Q s, S s⟫_ℝ) μ :=
    integrable_inner_of_memLp hQm hSm hQ (law_memLp_centeredOffset σ b p hc hδ₂ hr)
  have hZS : Integrable (fun s => ⟪Z s, S s⟫_ℝ) μ₀ :=
    integrable_inner_of_memLp hZm hSm hZ (law_memLp_centeredOffset σ b p hc₀ hδ₂ hr₀)
  have hQR : Integrable (fun s => ⟪Q s, R s⟫_ℝ) μ :=
    integrable_inner_of_memLp hQm hRm hQ hr
  have hZR : Integrable (fun s => ⟪Z s, R s⟫_ℝ) μ₀ :=
    integrable_inner_of_memLp hZm hRm hZ hr₀
  have hrw : μ₀ = μ.withDensity (fun s => ENNReal.ofReal (L s)) :=
    law_zero_eq_shifted_withDensity σ a p hδ
  have hLm : Measurable (fun s => ENNReal.ofReal (L s)) :=
    ENNReal.measurable_ofReal.comp (measurable_ratio a hδ)
  have hLt : ∀ᵐ s ∂μ, ENNReal.ofReal (L s) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hL (s : Transcript d) : (ENNReal.ofReal (L s)).toReal = L s :=
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hweighted : Integrable (fun s => L s * ⟪Z s, S s⟫_ℝ) μ := by
    rw [hrw] at hZS
    simpa only [hL, smul_eq_mul] using (integrable_withDensity_iff_integrable_smul' hLm hLt).mp hZS
  have hweight : (∫ s, ⟪Z s, S s⟫_ℝ ∂μ₀) = ∫ s, L s * ⟪Z s, S s⟫_ℝ ∂μ := by
    rw [hrw, integral_withDensity_eq_integral_toReal_smul hLm hLt]
    simp only [hL, smul_eq_mul]
  have hsplitQ : (∫ s, ⟪Q s, S s⟫_ℝ ∂μ) =
      (∫ s, ⟪Q s, R s⟫_ℝ ∂μ) - (1 - b) * (∫ s, ⟪Q s, v s⟫_ℝ ∂μ) := by
    have he (s : Transcript d) : ⟪Q s, S s⟫_ℝ = ⟪Q s, R s⟫_ℝ - (1 - b) * ⟪Q s, v s⟫_ℝ := by
      exact (inner_sub_right _ _ _).trans (by rw [real_inner_smul_right])
    simp_rw [he]
    rw [integral_sub hQR (hQv.const_mul _), integral_const_mul]
  have hsplitZ : (∫ s, ⟪Z s, S s⟫_ℝ ∂μ₀) =
      (∫ s, ⟪Z s, R s⟫_ℝ ∂μ₀) - (1 - b) * (∫ s, ⟪Z s, v s⟫_ℝ ∂μ₀) := by
    have he (s : Transcript d) : ⟪Z s, S s⟫_ℝ = ⟪Z s, R s⟫_ℝ - (1 - b) * ⟪Z s, v s⟫_ℝ := by
      exact (inner_sub_right _ _ _).trans (by rw [real_inner_smul_right])
    simp_rw [he]
    rw [integral_sub hZR (hZv.const_mul _), integral_const_mul]
  have hz : (∫ s, ⟪Z s, R s⟫_ℝ ∂μ₀) = 0 := by
    simpa only [Z, R, μ₀, hb] using integral_zero_cross σ a p (hb ▸ hr₀)
  have hsender : (∫ s, ⟪Q s, v s⟫_ℝ ∂μ) = ∫ s, ⟪Z s, v s⟫_ℝ ∂μ₀ :=
    integral_sender_cross_eq σ a b p hδ
  change _ = ∫ s, ⟪S s, correction a b δ s⟫_ℝ ∂μ
  have he (s : Transcript d) : ⟪S s, correction a b δ s⟫_ℝ =
      ⟪Q s, S s⟫_ℝ - L s * ⟪Z s, S s⟫_ℝ := by
    rw [correction_eq_residual_sub, inner_sub_right, real_inner_smul_right]
    rw [real_inner_comm (S s) (Q s), real_inner_comm (S s) (Z s)]
  simp_rw [he]
  rw [integral_sub hQS hweighted, ← hweight, hsplitQ, hsplitZ, hz, hsender]
  ring

/-- The stationary identity in the form used for Young absorption. -/
theorem comparisonCost_eq_correction (σ t a b : ℝ) (p : NonSignalingPolicy d)
    (hb : b = gain (a * σ)) (hstat : t * (a - 1) + (1 - b)^2 * a = 0)
    {δ : SenderMark d → Signal d} (hδ : Measurable δ) (hδ₂ : MemLp δ 2 (senderLaw σ p))
    (hr : MemLp (receiverOffset b) 2 (law σ p (shiftedAction a δ)))
    (hr₀ : MemLp (receiverOffset b) 2 (law σ p (affineAction a))) :
    comparisonCost σ t a p δ - referenceCost d σ t a b =
      t * (∫ m, ‖δ m‖ ^ 2 ∂senderLaw σ p) +
      (∫ s, ‖centeredOffset b δ s‖ ^ 2 ∂law σ p (shiftedAction a δ)) -
      2 * (∫ s, ⟪centeredOffset b δ s, correction a b δ s⟫_ℝ ∂law σ p (shiftedAction a δ)) := by
  rw [comparisonCost_stationary σ t a b p hstat hδ hδ₂ hr,
    integral_cross_eq_correction σ a b p hb hδ hδ₂ hr hr₀]

@[fun_prop] theorem measurable_correction (a b : ℝ) {δ : SenderMark d → Signal d}
    (hδ : Measurable δ) : Measurable (correction a b δ) := by
  unfold correction
  fun_prop

set_option maxHeartbeats 600000 in
/-- A bounded displacement gives a square-integrable likelihood correction.
The proof uses the exact second-power tilt on the original sender marginal. -/
theorem law_memLp_correction_of_bound (σ a b h : ℝ) (p : NonSignalingPolicy d)
    {δ : SenderMark d → Signal d} (hδ : Measurable δ) (hh : 0 ≤ h)
    (hbound : ∀ m, ‖δ m‖ ≤ h) :
    MemLp (correction a b δ) 2 (law σ p (shiftedAction a δ)) := by
  let μ := law σ p (shiftedAction a δ)
  let P := (senderLaw σ p).prod (sourceLaw d 1)
  let Z : SenderMark d × Signal d → Signal d := fun z =>
    (1 - b) • (a • z.1.1) - b • (z.2 + δ z.1)
  let W : SenderMark d × Signal d → Signal d := fun z =>
    (1 - b) • (a • z.1.1) - b • (z.2 - δ z.1)
  let V : Transcript d → Signal d := fun s => ratio a δ s • zeroResidual a b s
  have hZm : Measurable Z := by unfold Z; fun_prop
  have hVm : Measurable V := by unfold V; fun_prop
  have hδ₂ : MemLp δ 2 (senderLaw σ p) :=
    MemLp.of_bound hδ.aestronglyMeasurable h (ae_of_all _ hbound)
  have hX : MemLp (Prod.fst : SenderMark d → Signal d) 2 (senderLaw σ p) := by
    have hmap := source_memLp_two d σ
    rw [← senderLaw_map_source σ p] at hmap
    exact hmap.comp_of_map measurable_fst.aemeasurable
  have hN : MemLp (Prod.snd : SenderMark d × Signal d → Signal d) 2 P :=
    (source_memLp_two d 1).comp_snd _
  have hW : MemLp W 2 P :=
    ((((hX.comp_fst _).const_smul a).const_smul (1 - b))).sub
      ((hN.sub (hδ₂.comp_fst _)).const_smul b)
  have hV : MemLp V 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hVm.aestronglyMeasurable).2
    refine ⟨(hVm.norm.pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).2 ?_⟩
    have hZF (s : Transcript d) : Z (senderNoise (shiftedAction a δ) s) = zeroResidual a b s := by
      simp only [Z, senderNoise, senderMark, noise, shiftedAction, affineAction, zeroResidual,
        sub_smul, one_smul, smul_sub, smul_add]
      abel
    have hWZ (z : SenderMark d × Signal d) : Z (z.1, z.2 - (2 : ℝ) • δ z.1) = W z := by
      have hv : (2 : ℝ) • δ z.1 = δ z.1 + δ z.1 := two_smul ℝ _
      simp only [Z, W, hv, sub_add_eq_sub_sub, sub_add_cancel]
    have he (s : Transcript d) : ENNReal.ofReal (‖V s‖ ^ 2) =
        ENNReal.ofReal (ratio a δ s ^ 2) * ENNReal.ofReal (‖Z (senderNoise (shiftedAction a δ) s)‖ ^ 2) := by
      rw [hZF, ← ENNReal.ofReal_mul (sq_nonneg _)]
      simp only [V, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [he]
    have htest : Measurable (fun z => ENNReal.ofReal (‖Z z‖ ^ 2)) := by fun_prop
    rw [law_lintegral_ratio_sq σ a p hδ htest]
    simp_rw [hWZ]
    have hI : Integrable (fun z => ‖W z‖ ^ 2) P := hW.integrable_norm_pow (by decide)
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (h ^ 2)) * ENNReal.ofReal (‖W z‖ ^ 2) ∂P := by
        refine lintegral_mono fun z => mul_le_mul' ?_ le_rfl
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
          nlinarith [hbound z.1, norm_nonneg (δ z.1), mul_nonneg
            (sub_nonneg.mpr (hbound z.1)) (add_nonneg hh (norm_nonneg (δ z.1)))]))
      _ < ⊤ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI.lintegral_lt_top
  exact (memLp_congr_ae (ae_of_all μ fun s => correction_eq_residual_sub a b δ s)).2
    ((law_memLp_noiseResidual σ a b p hδ).sub hV)

/-- Integrated Young absorption. The tracking penalty has coefficient one
outside the set on which the likelihood correction is supported. -/
theorem comparisonCost_young_on (σ t a b ε R : ℝ) (p : NonSignalingPolicy d)
    (hb : b = gain (a * σ)) (hstat : t * (a - 1) + (1 - b)^2 * a = 0) (hε : 0 < ε)
    {δ : SenderMark d → Signal d} (hδ : Measurable δ) (hδ₂ : MemLp δ 2 (senderLaw σ p))
    (hr : MemLp (receiverOffset b) 2 (law σ p (shiftedAction a δ)))
    (hr₀ : MemLp (receiverOffset b) 2 (law σ p (affineAction a)))
    (hg : MemLp (correction a b δ) 2 (law σ p (shiftedAction a δ)))
    {A : Set (Transcript d)} (hA : MeasurableSet A) (hG : ∀ s ∉ A, correction a b δ s = 0)
    (hbound : (∫ s, ‖correction a b δ s‖ ^ 2 ∂law σ p (shiftedAction a δ)) ≤
      t * ε / 2 * (∫ m, ‖δ m‖ ^ 2 ∂senderLaw σ p) + ε * R) :
    (t / 2) * (∫ m, ‖δ m‖ ^ 2 ∂senderLaw σ p) +
      (1 - ε) * (∫ s in A, ‖centeredOffset b δ s‖ ^ 2 ∂law σ p (shiftedAction a δ)) +
      (∫ s in Aᶜ, ‖centeredOffset b δ s‖ ^ 2 ∂law σ p (shiftedAction a δ)) - R ≤
      comparisonCost σ t a p δ - referenceCost d σ t a b := by
  let μ := law σ p (shiftedAction a δ)
  let S := centeredOffset b δ
  let G := correction a b δ
  have hs := law_memLp_centeredOffset σ b p (measurable_shiftedAction a hδ) hδ₂ hr
  have hcross : Integrable (fun s => ⟪S s, G s⟫_ℝ) μ :=
    integrable_inner_of_memLp (measurable_centeredOffset b hδ) (measurable_correction a b hδ) hs hg
  have hs₂ : Integrable (fun s => ‖S s‖ ^ 2) μ := hs.integrable_norm_pow (by decide)
  have hg₂ : Integrable (fun s => ‖G s‖ ^ 2) μ := hg.integrable_norm_pow (by decide)
  have hi := integral_mono (hcross.const_mul 2)
    (((hs₂.indicator hA).const_mul ε).add (hg₂.const_mul ε⁻¹)) (fun s => by
      by_cases hmem : s ∈ A
      · simpa only [Pi.add_apply, Set.indicator_of_mem hmem] using young_inner hε (S s) (G s)
      · have hzero : G s = 0 := hG s hmem
        simp [hzero, Set.indicator_of_notMem hmem])
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add ((hs₂.indicator hA).const_mul ε) (hg₂.const_mul ε⁻¹),
    integral_const_mul, integral_indicator hA, integral_const_mul] at hi
  have he := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hε.le)
  rw [show ε⁻¹ * (t * ε / 2 * (∫ m, ‖δ m‖ ^ 2 ∂senderLaw σ p) + ε * R) =
    t / 2 * (∫ m, ‖δ m‖ ^ 2 ∂senderLaw σ p) + R by field_simp [hε.ne']] at he
  rw [comparisonCost_eq_correction σ t a b p hb hstat hδ hδ₂ hr hr₀]
  change _ + (1 - ε) * (∫ s in A, ‖S s‖ ^ 2 ∂μ) + (∫ s in Aᶜ, ‖S s‖ ^ 2 ∂μ) - R ≤
    _ + (∫ s, ‖S s‖ ^ 2 ∂μ) - 2 * (∫ s, ⟪S s, G s⟫_ℝ ∂μ)
  change ε⁻¹ * (∫ s, ‖G s‖ ^ 2 ∂μ) ≤ _ at he
  rw [← integral_add_compl hA hs₂]
  linarith only [hi, he]

/-- The paper's clipping retains the full receiver penalty on the discarded
sender event, where the centered offset is the receiver offset. -/
theorem comparisonCost_young_clipped (σ t a b h ε R : ℝ) (p : NonSignalingPolicy d)
    (hb : b = gain (a * σ)) (hstat : t * (a - 1) + (1 - b)^2 * a = 0)
    (hh : 0 ≤ h) (hε : 0 < ε)
    (hr : MemLp (receiverOffset b) 2 (law σ p (shiftedAction a (clippedShift a h))))
    (hr₀ : MemLp (receiverOffset b) 2 (law σ p (affineAction a)))
    (hbound : (∫ s, ‖correction a b (clippedShift a h) s‖ ^ 2
        ∂law σ p (shiftedAction a (clippedShift a h))) ≤
      t * ε / 2 * (∫ m, ‖clippedShift a h m‖ ^ 2 ∂senderLaw σ p) + ε * R) :
    (t / 2) * (∫ m, ‖clippedShift a h m‖ ^ 2 ∂senderLaw σ p) +
      (1 - ε) * (∫ s in retained a h, ‖centeredOffset b (clippedShift a h) s‖ ^ 2
        ∂law σ p (shiftedAction a (clippedShift a h))) +
      (∫ s in (retained a h)ᶜ, ‖receiverOffset b s‖ ^ 2
        ∂law σ p (shiftedAction a (clippedShift a h))) - R ≤
      comparisonCost σ t a p (clippedShift a h) - referenceCost d σ t a b := by
  have he : (∫ s in (retained a h)ᶜ, ‖receiverOffset b s‖ ^ 2
      ∂law σ p (shiftedAction a (clippedShift a h))) =
      ∫ s in (retained a h)ᶜ, ‖centeredOffset b (clippedShift a h) s‖ ^ 2
        ∂law σ p (shiftedAction a (clippedShift a h)) := by
    refine setIntegral_congr_fun (measurableSet_retained a h).compl fun s hs => ?_
    have hbad : ¬ ‖s.2.1 - a • s.1.1‖ ≤ h := hs
    simp [centeredOffset, clippedShift, senderMark, hbad]
  rw [he]
  have hg := law_memLp_correction_of_bound σ a b h p (measurable_clippedShift a h) hh (fun m => by
    unfold clippedShift
    split_ifs with hm
    · exact hm
    · simpa using hh)
  exact comparisonCost_young_on σ t a b ε R p hb hstat hε (measurable_clippedShift a h)
    (law_memLp_clippedShift σ a h p hh) hr hr₀ hg (measurableSet_retained a h)
    (fun _ hs => correction_clipped_zero hs) hbound

#print axioms referenceCost_eq_policyCost
#print axioms actual_cost_eq_comparison_add_tail
#print axioms comparisonCost_stationary
#print axioms integral_cross_eq_correction
#print axioms comparisonCost_eq_correction
#print axioms law_memLp_correction_of_bound
#print axioms law_memLp_receiverOffset_of_observation_bound
#print axioms comparisonCost_young_on
#print axioms comparisonCost_young_clipped

end Journal.Comparison
