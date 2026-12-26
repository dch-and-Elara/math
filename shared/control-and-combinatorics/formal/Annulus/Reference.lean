import Comparison.Cross

namespace Journal.Annulus

open Journal.Gaussian Journal.Comparison MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {d : ℕ}

def observationWindow (W : Set (Signal d)) : Set (Transcript d) :=
  (fun s => s.1.2) ⁻¹' W

theorem measurableSet_observationWindow {W : Set (Signal d)} (hW : MeasurableSet W) :
    MeasurableSet (observationWindow W) := hW.preimage (by fun_prop)

def radialAnnulus (d : ℕ) (R c₁ c₂ : ℝ) : Set (Signal d) :=
  {y | c₁ * R ≤ ‖y‖ ∧ ‖y‖ ≤ c₂ * R}

theorem measurableSet_radialAnnulus (R c₁ c₂ : ℝ) : MeasurableSet (radialAnnulus d R c₁ c₂) := by
  change MeasurableSet ({y : Signal d | c₁ * R ≤ ‖y‖} ∩ {y : Signal d | ‖y‖ ≤ c₂ * R})
  exact (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)

noncomputable def zeroLaw (σ : ℝ) (p : NonSignalingPolicy d) : Measure (Transcript d) :=
  law σ p (affineAction 0)

private theorem zero_noise (s : Transcript d) : noise (affineAction 0) s = s.1.2 := by
  simp [noise, affineAction]

theorem reference_map_senderObservation (σ : ℝ) (p : NonSignalingPolicy d) :
    (zeroLaw σ p).map (fun s => (senderMark s, s.1.2)) = (senderLaw σ p).prod (sourceLaw d 1) := by
  have he : (fun s : Transcript d => (senderMark s, s.1.2)) = senderNoise (affineAction 0) := by
    funext s
    simp [senderNoise, zero_noise]
  rw [he]
  exact law_map_senderNoise σ p (measurable_affineAction 0)

theorem reference_map_window_senderObservation (σ : ℝ) (p : NonSignalingPolicy d)
    {W : Set (Signal d)} (hW : MeasurableSet W) :
    ((zeroLaw σ p).restrict (observationWindow W)).map (fun s => (senderMark s, s.1.2)) =
      (senderLaw σ p).prod ((sourceLaw d 1).restrict W) := by
  let g : Transcript d → SenderMark d × Signal d := fun s => (senderMark s, s.1.2)
  have hg : Measurable g := measurable_senderMark.prodMk (by fun_prop)
  have he : observationWindow W = g ⁻¹' (univ ×ˢ W) := by ext s; simp [observationWindow, g]
  rw [he, ← Measure.restrict_map hg (MeasurableSet.univ.prod hW)]
  change ((zeroLaw σ p).map (fun s => (senderMark s, s.1.2))).restrict (univ ×ˢ W) = _
  rw [reference_map_senderObservation, ← Measure.prod_restrict, Measure.restrict_univ]

theorem reference_sender_lintegral (σ : ℝ) (p : NonSignalingPolicy d)
    {W : Set (Signal d)} (hW : MeasurableSet W) {f : SenderMark d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s in observationWindow W, f (senderMark s) ∂zeroLaw σ p) =
      (∫⁻ m, f m ∂senderLaw σ p) * sourceLaw d 1 W := by
  let g : Transcript d → SenderMark d × Signal d := fun s => (senderMark s, s.1.2)
  have hg : Measurable g := measurable_senderMark.prodMk (by fun_prop)
  have hf' : Measurable (fun z : SenderMark d × Signal d => f z.1) := hf.comp measurable_fst
  change (∫⁻ s in observationWindow W, (fun z : SenderMark d × Signal d => f z.1) (g s) ∂zeroLaw σ p) = _
  rw [← lintegral_map hf' hg, reference_map_window_senderObservation σ p hW,
    lintegral_prod _ hf'.aemeasurable]
  simp_rw [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ hf]

/-- The Gaussian-weighted static second moment of the actual receiver. -/
noncomputable def centralReceiverSquare (p : NonSignalingPolicy d) (W : Set (Signal d)) : ℝ≥0∞ :=
  ∫⁻ y in W, noiseLikelihood y * ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 2) ∂receiverKernel p y

theorem reference_receiver_lintegral (σ : ℝ) (p : NonSignalingPolicy d)
    {F : ReceiverMark d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ s, F (receiverMark s) ∂zeroLaw σ p) =
      ∫⁻ y, noiseLikelihood y * ∫⁻ v, F (y,v) ∂receiverKernel p y := by
  let G : Signal d × ReceiverMark d → ℝ≥0∞ := F ∘ Prod.snd
  have hG : Measurable G := hF.comp measurable_snd
  change (∫⁻ s, G (receiverTranscript s) ∂zeroLaw σ p) = _
  rw [← lintegral_map hG measurable_receiverTranscript, zeroLaw, law_affine_map_receiverTranscript]
  have hD : Measurable (fun z : Signal d × ReceiverMark d => noiseLikelihood z.2.1) :=
    (noiseLikelihood_measurable d).comp (measurable_fst.comp measurable_snd)
  simp only [zero_smul, sub_zero]
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hG]
  let H : ReceiverMark d → ℝ≥0∞ := fun z => noiseLikelihood z.1 * F z
  have hH : Measurable H := ((noiseLikelihood_measurable d).comp measurable_fst).mul hF
  have hH' : Measurable (fun z : Signal d × ReceiverMark d => H z.2) := hH.comp measurable_snd
  change (∫⁻ z : Signal d × ReceiverMark d, H z.2 ∂(sourceLaw d σ).prod (receiverBase p)) = _
  rw [lintegral_prod _ hH'.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [receiverBase, Measure.lintegral_compProd hH]
  refine lintegral_congr fun y => ?_
  have hy : Measurable (fun v : Signal d => F (y,v)) := hF.comp (by fun_prop)
  dsimp only [H]
  exact lintegral_const_mul (μ := receiverKernel p y) (noiseLikelihood y) hy

theorem centralReceiverSquare_eq_reference (σ : ℝ) (p : NonSignalingPolicy d)
    {W : Set (Signal d)} (hW : MeasurableSet W) :
    centralReceiverSquare p W = ∫⁻ s in observationWindow W, ENNReal.ofReal (‖s.2.2‖ ^ 2) ∂zeroLaw σ p := by
  let F : ReceiverMark d → ℝ≥0∞ := (Prod.fst ⁻¹' W).indicator (fun z => ENNReal.ofReal (‖z.2‖ ^ 2))
  have hF : Measurable F := (show Measurable (fun z : ReceiverMark d => ENNReal.ofReal (‖z.2‖ ^ 2))
    from by fun_prop).indicator (hW.preimage measurable_fst)
  have he (s : Transcript d) : (observationWindow W).indicator (fun s => ENNReal.ofReal (‖s.2.2‖ ^ 2)) s =
      F (receiverMark s) := by
    by_cases hs : s.1.2 ∈ W <;> simp [F, observationWindow, receiverMark, hs]
  rw [← lintegral_indicator (measurableSet_observationWindow hW)]
  simp_rw [he]
  rw [reference_receiver_lintegral σ p hF, centralReceiverSquare, ← lintegral_indicator hW]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ W <;> simp [F, hy]

#print axioms reference_map_window_senderObservation
#print axioms centralReceiverSquare_eq_reference

end Journal.Annulus
