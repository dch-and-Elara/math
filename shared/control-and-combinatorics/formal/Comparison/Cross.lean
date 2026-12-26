import Comparison.Algebra
import Gaussian.SourceMoment
import Posterior.Square
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

namespace Journal.Comparison

open Journal.Gaussian Journal.Posterior MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

theorem source_memLp_two (d : ℕ) (σ : ℝ) : MemLp (id : Signal d → Signal d) 2 (sourceLaw d σ) := by
  let := sourceLaw_isGaussian d σ
  exact IsGaussian.memLp_two_id

theorem senderLaw_map_source (σ : ℝ) (p : NonSignalingPolicy d) :
    (senderLaw σ p).map Prod.fst = sourceLaw d σ := by
  ext S hS
  rw [Measure.map_apply measurable_fst hS, senderLaw,
    Measure.compProd_apply (measurable_fst hS)]
  have he (x : Signal d) : (senderKernel p x) (Prod.mk x ⁻¹' (Prod.fst ⁻¹' S)) =
      S.indicator 1 x := by
    by_cases hx : x ∈ S
    · have hs : Prod.mk x ⁻¹' (Prod.fst ⁻¹' S) = (Set.univ : Set (Signal d)) := by ext y; simp [hx]
      rw [hs, measure_univ, Set.indicator_of_mem hx]
      rfl
    · have hs : Prod.mk x ⁻¹' (Prod.fst ⁻¹' S) = (∅ : Set (Signal d)) := by ext y; simp [hx]
      rw [hs, measure_empty, Set.indicator_of_notMem hx]
  simp_rw [he]
  exact lintegral_indicator_one hS

theorem law_memLp_source (σ : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) :
    MemLp (fun s : Transcript d => s.1.1) 2 (law σ p c) := by
  have hmap : (law σ p c).map (fun s => s.1.1) = sourceLaw d σ := by
    rw [show (fun s : Transcript d => s.1.1) = Prod.fst ∘ senderMark from rfl,
      ← Measure.map_map measurable_fst measurable_senderMark, law_map_senderMark σ p hc,
      senderLaw_map_source σ p]
  have h := source_memLp_two d σ
  rw [← hmap] at h
  exact h.comp_of_map (by fun_prop)

theorem law_memLp_noise (σ : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) :
    MemLp (noise c) 2 (law σ p c) := by
  have h := source_memLp_two d 1
  rw [← law_map_noise σ p hc] at h
  exact h.comp_of_map (measurable_noise hc).aemeasurable

theorem law_memLp_sender (σ : ℝ) (p : NonSignalingPolicy d)
    {c δ : SenderMark d → Signal d} (hc : Measurable c)
    (hδ : MemLp δ 2 (senderLaw σ p)) :
    MemLp (fun s => δ (senderMark s)) 2 (law σ p c) := by
  rw [← law_map_senderMark σ p hc] at hδ
  exact hδ.comp_of_map measurable_senderMark.aemeasurable

theorem integrable_inner_of_memLp {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {f g : T → Signal d} (hf : Measurable f) (hg : Measurable g)
    (hf₂ : MemLp f 2 μ) (hg₂ : MemLp g 2 μ) : Integrable (fun x => ⟪f x, g x⟫_ℝ) μ := by
  have h₁ : Integrable (fun x => ‖f x‖ ^ 2) μ := hf₂.integrable_norm_pow (by norm_num)
  have h₂ : Integrable (fun x => ‖g x‖ ^ 2) μ := hg₂.integrable_norm_pow (by norm_num)
  refine (h₁.add h₂).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  change ‖f x‖ * ‖g x‖ ≤ ‖f x‖ ^ 2 + ‖g x‖ ^ 2
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖), sq_nonneg ‖f x‖, sq_nonneg ‖g x‖]

theorem law_integral_senderNoise (σ : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c)
    {f : SenderMark d × Signal d → ℝ} (hf : Measurable f) :
    (∫ s, f (senderNoise c s) ∂law σ p c) =
      ∫ z, f z ∂(senderLaw σ p).prod (sourceLaw d 1) := by
  have hi := integral_map (μ := law σ p c) (measurable_senderNoise hc).aemeasurable
    hf.aestronglyMeasurable
  rw [law_map_senderNoise σ p hc] at hi
  exact hi.symm

/-- The sender-only displacement has zero pairing with the channel noise. -/
theorem integral_noise_inner_sender_zero (σ : ℝ) (p : NonSignalingPolicy d)
    {c δ : SenderMark d → Signal d} (hc : Measurable c) (hδ : Measurable δ)
    (hδ₂ : MemLp δ 2 (senderLaw σ p)) :
    ∫ s, ⟪noise c s, δ (senderMark s)⟫_ℝ ∂law σ p c = 0 := by
  let f : SenderMark d × Signal d → ℝ := fun z => ⟪z.2, δ z.1⟫_ℝ
  have hf : Measurable f := by
    unfold f
    fun_prop
  have hi : Integrable f ((senderLaw σ p).prod (sourceLaw d 1)) :=
    integrable_inner_of_memLp measurable_snd (hδ.comp measurable_fst)
      ((source_memLp_two d 1).comp_snd _) (hδ₂.comp_fst _)
  change (∫ s, f (senderNoise c s) ∂law σ p c) = _
  rw [law_integral_senderNoise σ p hc hf, integral_prod f hi]
  have hz (m : SenderMark d) : (∫ n, f (m, n) ∂sourceLaw d 1) = 0 := by
    rw [sourceLaw_one_eq_std]
    simpa only [f, one_smul] using stdGaussian_inner_zero 1 (δ m)
  simp_rw [hz]
  exact integral_zero _ _

theorem law_affine_map_receiverTranscript (σ a : ℝ) (p : NonSignalingPolicy d) :
    (law σ p (affineAction a)).map receiverTranscript =
      ((sourceLaw d σ).prod (receiverBase p)).withDensity
        (fun z => noiseLikelihood (z.2.1 - a • z.1)) := by
  let w : Signal d × ReceiverMark d → ℝ≥0∞ := fun z => noiseLikelihood (z.2.1 - a • z.1)
  have hw : Measurable w := (noiseLikelihood_measurable d).comp (by fun_prop)
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg measurable_receiverTranscript]
  change (∫⁻ s, g (receiverTranscript s) ∂(staticLaw σ p).withDensity (fun s => w (receiverTranscript s))) =
    ∫⁻ z, g z ∂((sourceLaw d σ).prod (receiverBase p)).withDensity w
  have hw' : Measurable (fun s => w (receiverTranscript s)) := hw.comp measurable_receiverTranscript
  have hg' : Measurable (fun s => g (receiverTranscript s)) := hg.comp measurable_receiverTranscript
  rw [lintegral_withDensity_eq_lintegral_mul _ hw' hg', lintegral_withDensity_eq_lintegral_mul _ hw hg,
    ← staticLaw_map_receiverTranscript σ p, lintegral_map (hw.mul hg) measurable_receiverTranscript]
  exact lintegral_congr fun _ => rfl

/-- At zero displacement the posterior residual is orthogonal to the actual
receiver offset. The receiver input and its output mark remain in the proof. -/
theorem integral_zero_cross (σ a : ℝ) (p : NonSignalingPolicy d)
    (hr : MemLp (receiverOffset (gain (a * σ))) 2 (law σ p (affineAction a))) :
    ∫ s, ⟪zeroResidual a (gain (a * σ)) s, receiverOffset (gain (a * σ)) s⟫_ℝ
      ∂law σ p (affineAction a) = 0 := by
  let b := gain (a * σ)
  let f : Signal d × ReceiverMark d → ℝ := fun z => ⟪a • z.1 - b • z.2.1, z.2.2 - b • z.2.1⟫_ℝ
  let w : Signal d × ReceiverMark d → ℝ≥0∞ := fun z => noiseLikelihood (z.2.1 - a • z.1)
  let μ := (sourceLaw d σ).prod (receiverBase p)
  have hf : Measurable f := by unfold f; fun_prop
  have hw : Measurable w := (noiseLikelihood_measurable d).comp (by fun_prop)
  have hwtop : ∀ᵐ z ∂μ, w z < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hres : MemLp (zeroResidual a b) 2 (law σ p (affineAction a)) := by
    have hX := ((law_memLp_source σ p (measurable_affineAction a)).const_smul a).const_smul (1 - b)
    have hN := (law_memLp_noise σ p (measurable_affineAction a)).const_smul b
    have h := hX.sub hN
    convert h using 1
    funext s
    simp only [zeroResidual, noise, affineAction, senderMark, Pi.sub_apply, Pi.smul_apply,
      sub_smul, one_smul, smul_sub]
    abel
  have hi : Integrable (fun s => f (receiverTranscript s)) (law σ p (affineAction a)) :=
    integrable_inner_of_memLp (measurable_zeroResidual a b) (measurable_receiverOffset b) hres hr
  have hmap := law_affine_map_receiverTranscript σ a p
  have hi' : Integrable f (μ.withDensity w) := by
    change (law σ p (affineAction a)).map receiverTranscript = μ.withDensity w at hmap
    rw [← hmap]
    exact (integrable_map_measure hf.aestronglyMeasurable measurable_receiverTranscript.aemeasurable).2 hi
  have hweighted : Integrable (fun z => (w z).toReal • f z) μ :=
    (integrable_withDensity_iff_integrable_smul' hw hwtop).mp hi'
  change (∫ s, f (receiverTranscript s) ∂law σ p (affineAction a)) = _
  rw [← integral_map measurable_receiverTranscript.aemeasurable hf.aestronglyMeasurable, hmap,
    integral_withDensity_eq_integral_toReal_smul hw hwtop, integral_prod_symm _ hweighted]
  have hz (z : ReceiverMark d) :
      (∫ x, (w (x, z)).toReal • f (x, z) ∂sourceLaw d σ) = 0 := by
    change (∫ x, (noiseLikelihood (z.1 - a • x)).toReal •
      ⟪a • x - gain (a * σ) • z.1, z.2 - b • z.1⟫_ℝ ∂sourceLaw d σ) = 0
    rw [posterior_integral_smul σ a z.1 (f := fun x =>
      ⟪a • x - gain (a * σ) • z.1, z.2 - b • z.1⟫_ℝ) (by fun_prop)]
    simp_rw [posterior_action_residual, sub_self, add_zero, stdGaussian_inner_zero, smul_zero]
  simp_rw [hz]
  exact integral_zero _ _

/-- The term paired with the sender-only displacement agrees in both laws. -/
theorem integral_sender_cross_eq (σ a b : ℝ) (p : NonSignalingPolicy d)
    {δ : SenderMark d → Signal d} (hδ : Measurable δ) :
    (∫ s, ⟪noiseResidual a b δ s, δ (senderMark s)⟫_ℝ ∂law σ p (shiftedAction a δ)) =
      ∫ s, ⟪zeroResidual a b s, δ (senderMark s)⟫_ℝ ∂law σ p (affineAction a) := by
  let f : SenderMark d × Signal d → ℝ := fun z => ⟪(1 - b) • (a • z.1.1) - b • z.2, δ z.1⟫_ℝ
  have hf : Measurable f := by unfold f; fun_prop
  have hshift := law_integral_senderNoise σ p (measurable_shiftedAction a hδ) hf
  have hzero := law_integral_senderNoise σ p (measurable_affineAction a) hf
  have he (s : Transcript d) : (1 - b) • (a • s.1.1) - b • noise (affineAction a) s =
      zeroResidual a b s := by
    simp only [noise, affineAction, senderMark, zeroResidual, sub_smul, one_smul, smul_sub]
    abel
  calc
    _ = _ := hshift.trans hzero.symm
    _ = _ := by simp only [f, senderNoise, senderMark, he]

set_option maxHeartbeats 600000 in
/-- The second-power likelihood tilt has an explicit translated Gaussian
law, conditionally on the unchanged sender mark. -/
theorem law_lintegral_ratio_sq (σ a : ℝ) (p : NonSignalingPolicy d)
    {δ : SenderMark d → Signal d} (hδ : Measurable δ)
    {F : SenderMark d × Signal d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ s, ENNReal.ofReal (ratio a δ s ^ 2) * F (senderNoise (shiftedAction a δ) s)
      ∂law σ p (shiftedAction a δ)) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (‖δ z.1‖ ^ 2)) * F (z.1, z.2 - (2 : ℝ) • δ z.1)
        ∂(senderLaw σ p).prod (sourceLaw d 1) := by
  let g : SenderMark d × Signal d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (-⟪z.2, δ z.1⟫_ℝ - ‖δ z.1‖ ^ 2 / 2) ^ 2) * F z
  let k : SenderMark d × Signal d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (‖δ z.1‖ ^ 2)) * F (z.1, z.2 - (2 : ℝ) • δ z.1)
  have hg : Measurable g := by unfold g; fun_prop
  have hk : Measurable k := by unfold k; fun_prop
  change (∫⁻ s, g (senderNoise (shiftedAction a δ) s) ∂law σ p (shiftedAction a δ)) = ∫⁻ z, k z ∂_
  rw [law_lintegral_senderNoise σ p (measurable_shiftedAction a hδ) hg,
    lintegral_prod _ hg.aemeasurable, lintegral_prod _ hk.aemeasurable]
  refine lintegral_congr fun m => ?_
  have hgm : Measurable (fun n : Signal d => g (m, n)) := hg.comp (by fun_prop)
  have hkm : Measurable (fun n : Signal d => k (m, n)) := hk.comp (by fun_prop)
  rw [physical_noise_test hgm, physical_noise_test hkm]
  let f : Signal d → ℝ≥0∞ := fun n => noiseLikelihood n * k (m, n)
  change _ = ∫⁻ n, f n ∂volume
  rw [← lintegral_add_right_eq_self (μ := volume) f ((2 : ℝ) • δ m)]
  refine lintegral_congr fun n => ?_
  simp only [g, f, k, add_sub_cancel_right, ← mul_assoc, noiseLikelihood_ratio_sq]
  ac_rfl

#print axioms integral_noise_inner_sender_zero
#print axioms integral_zero_cross
#print axioms integral_sender_cross_eq
#print axioms law_lintegral_ratio_sq

end Journal.Comparison
