import Correction.Finite

namespace Journal.CentralReceiver

open Journal.Gaussian Journal.Comparison Journal.ComparisonBound Journal.Coarse
  Journal.Correction MeasureTheory Set

variable {d : ℕ}

/-- On the discarded event the clipped action is the affine action. Both
laws restrict to the same measure on the complete marked transcript. -/
theorem clippedLaw_restrict_eq_affine_discarded (σ a h : ℝ) (p : NonSignalingPolicy d) :
    (clippedLaw σ a h p).restrict (discarded d a h) =
      (law σ p (affineAction a)).restrict (discarded d a h) := by
  unfold clippedLaw law
  rw [restrict_withDensity (measurableSet_discarded a h), restrict_withDensity (measurableSet_discarded a h)]
  apply withDensity_congr_ae
  change ∀ᵐ s ∂(staticLaw σ p).restrict (discarded d a h),
    noiseLikelihood (noise (shiftedAction a (clippedShift a h)) s) =
      noiseLikelihood (noise (affineAction a) s)
  filter_upwards [ae_restrict_mem (measurableSet_discarded (d := d) a h)] with s hs
  have hn := not_le_of_gt ((mem_discarded_iff a h s).mp hs)
  simp [noise, shiftedAction, clippedShift, senderMark, hn]

/-- The equality is inherited by every subevent of the discarded event. -/
theorem clippedLaw_restrict_eq_affine_of_subset (σ a h : ℝ) (p : NonSignalingPolicy d)
    {E : Set (Transcript d)} (hE : E ⊆ discarded d a h) :
    (clippedLaw σ a h p).restrict E = (law σ p (affineAction a)).restrict E := by
  have he := congrArg (fun μ : Measure (Transcript d) => μ.restrict E)
    (clippedLaw_restrict_eq_affine_discarded σ a h p)
  simpa only [Measure.restrict_restrict_of_subset hE] using he

theorem clippedLaw_apply_eq_affine_of_subset (σ a h : ℝ) (p : NonSignalingPolicy d)
    {E : Set (Transcript d)} (hE : E ⊆ discarded d a h) :
    clippedLaw σ a h p E = law σ p (affineAction a) E := by
  have he := congrArg (fun μ : Measure (Transcript d) => μ univ)
    (clippedLaw_restrict_eq_affine_of_subset σ a h p hE)
  simpa only [Measure.restrict_apply_univ] using he

theorem clippedLaw_setIntegral_eq_affine_of_subset (σ a h : ℝ) (p : NonSignalingPolicy d)
    {E : Set (Transcript d)} (hE : E ⊆ discarded d a h) (f : Transcript d → ℝ) :
    (∫ s in E, f s ∂clippedLaw σ a h p) = ∫ s in E, f s ∂law σ p (affineAction a) := by
  rw [clippedLaw_restrict_eq_affine_of_subset σ a h p hE]

set_option maxHeartbeats 700000 in
/-- An affine reference estimate intrinsically on the discarded event. It
charges the cap only to the discarded mass and the affine action only to
the discarded source second moment. -/
theorem affine_receiverOffset_sq_discarded_le (σ a β h B : ℝ) (p : NonSignalingPolicy d)
    (hh : 0 ≤ h) (hb : |1 - β| ≤ 1)
    (hB : ∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B) :
    (∫ s in discarded d a h, ‖receiverOffset β s‖ ^ 2 ∂law σ p (affineAction a)) ≤
      (2 * B ^ 2 + 4 * noiseSquare d) * (actualLaw σ p).real (discarded d a h) +
        4 * a ^ 2 * discardedSourceSquare σ a h p := by
  let μ := law σ p (affineAction a)
  let D := discarded d a h
  let Dm := discardedMark d a h
  let ν := (senderLaw σ p).restrict Dm
  let P := ν.prod (sourceLaw d 1)
  let H : SenderMark d × Signal d → ℝ := fun z => 2 * B ^ 2 + 4 * ‖a • z.1.1‖ ^ 2 + 4 * ‖z.2‖ ^ 2
  have hHm : Measurable H := by unfold H; fun_prop
  have hc := measurable_affineAction (d := d) a
  have hX : Integrable (fun m : SenderMark d => ‖m.1‖ ^ 2) ν :=
    ((sender_memLp_source σ p).integrable_norm_pow (by decide)).restrict
  have hU : Integrable (fun z : SenderMark d × Signal d => ‖a • z.1.1‖ ^ 2) P := by
    have hu : Integrable (fun m : SenderMark d => ‖a • m.1‖ ^ 2) ν :=
      (((sender_memLp_source σ p).const_smul a).integrable_norm_pow (by decide)).restrict
    exact hu.comp_fst _
  have hN : Integrable (fun z : SenderMark d × Signal d => ‖z.2‖ ^ 2) P :=
    (source_square_integrable d 1).comp_snd _
  have hH : Integrable H P := ((integrable_const _).add (hU.const_mul 4)).add (hN.const_mul 4)
  have hm : (μ.restrict D).map (senderNoise (affineAction a)) = P :=
    map_discarded_senderNoise σ a h p hc
  have hIm : Integrable (fun s => H (senderNoise (affineAction a) s)) (μ.restrict D) := by
    rw [← hm] at hH
    exact (integrable_map_measure hHm.aestronglyMeasurable (measurable_senderNoise hc).aemeasurable).1 hH
  have hXμ := integral_discarded_senderMark σ a h p measurable_snd
    (f := fun m => ‖m.1‖ ^ 2) (by fun_prop)
  rw [law_actual σ p] at hXμ
  have hmMark : ((actualLaw σ p).restrict D).map senderMark = ν := by
    rw [← law_actual σ p]
    exact map_discarded_senderMark σ a h p measurable_snd
  have hMass : ν.real univ = (actualLaw σ p).real D := by
    rw [← hmMark, Measure.real, Measure.map_apply measurable_senderMark MeasurableSet.univ]
    simp [Measure.real]
  have hac : μ ≪ staticLaw σ p := withDensity_absolutelyContinuous _ _
  have hcap : ∀ᵐ s ∂μ.restrict D, ‖receiverOffset β s‖ ^ 2 ≤ H (senderNoise (affineAction a) s) := by
    filter_upwards [ae_restrict_of_ae (hac.ae_le hB)] with s hs
    have hr : receiverOffset β s = (s.2.2 - s.1.2) + (1 - β) • (a • s.1.1 + noise (affineAction a) s) := by
      simp only [receiverOffset, noise, affineAction, senderMark, sub_smul, one_smul, smul_add, smul_sub]
      abel
    rw [hr]
    exact receiverOffset_sample_bound B β hb _ _ _ hs
  have hr := (receiverOffset_moments_of_static_bound σ a β h B p hh hB).2
  have hr₂ : Integrable (fun s => ‖receiverOffset β s‖ ^ 2) μ := hr.integrable_norm_pow (by decide)
  calc
    _ ≤ ∫ s in D, H (senderNoise (affineAction a) s) ∂μ := integral_mono_ae hr₂.restrict hIm hcap
    _ = ∫ z, H z ∂P := integral_discarded_senderNoise σ a h p hc hHm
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

#print axioms clippedLaw_restrict_eq_affine_discarded
#print axioms clippedLaw_restrict_eq_affine_of_subset
#print axioms clippedLaw_apply_eq_affine_of_subset
#print axioms clippedLaw_setIntegral_eq_affine_of_subset
#print axioms affine_receiverOffset_sq_discarded_le

end Journal.CentralReceiver
