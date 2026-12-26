import Comparison.Law
import Mathlib.Probability.Kernel.MeasurableLIntegral

namespace Journal.Localization

open Journal.Gaussian Journal.Comparison MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The static slice at observation `y`, retaining the source and both actions. -/
noncomputable def staticAt (σ : ℝ) (p : NonSignalingPolicy d) (y : Signal d) :
    Measure (Signal d × (Signal d × Signal d)) :=
  (sourceLaw d σ).compProd (p.joint.comap (fun x => (x, y)) (by fun_prop))

instance (σ : ℝ) (p : NonSignalingPolicy d) (y : Signal d) : IsProbabilityMeasure (staticAt σ p y) := by
  unfold staticAt
  infer_instance

def sliceEvent (A : Set (SenderMark d)) (B : Set (Signal d)) : Set (Signal d × (Signal d × Signal d)) :=
  {z | (z.1, z.2.1) ∈ A ∧ z.2.2 ∈ B}

theorem measurableSet_sliceEvent {A : Set (SenderMark d)} {B : Set (Signal d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : MeasurableSet (sliceEvent A B) :=
  (hA.preimage (by fun_prop)).inter (hB.preimage (by fun_prop))

def staticEvent (A : Set (SenderMark d)) (W B : Set (Signal d)) : Set (Transcript d) :=
  {s | s.1.2 ∈ W ∧ senderMark s ∈ A ∧ s.2.2 ∈ B}

theorem measurableSet_staticEvent {A : Set (SenderMark d)} {W B : Set (Signal d)}
    (hA : MeasurableSet A) (hW : MeasurableSet W) (hB : MeasurableSet B) :
    MeasurableSet (staticEvent A W B) :=
  (hW.preimage (by fun_prop)).inter ((hA.preimage measurable_senderMark).inter (hB.preimage (by fun_prop)))

theorem measurable_staticAt_apply (σ : ℝ) (p : NonSignalingPolicy d)
    {S : Set (Signal d × (Signal d × Signal d))} (hS : MeasurableSet S) :
    Measurable (fun y => staticAt σ p y S) := by
  simp only [staticAt, Measure.compProd_apply hS, Kernel.comap_apply]
  let H : Set (Transcript d) := {s | (s.1.1, s.2) ∈ S}
  have hH : MeasurableSet H := hS.preimage (by fun_prop)
  exact (Kernel.measurable_kernel_prodMk_left (κ := p.joint) hH).lintegral_prod_left'

theorem staticLaw_staticEvent (σ : ℝ) (p : NonSignalingPolicy d)
    {A : Set (SenderMark d)} {W B : Set (Signal d)}
    (hA : MeasurableSet A) (hW : MeasurableSet W) (hB : MeasurableSet B) :
    staticLaw σ p (staticEvent A W B) = ∫⁻ y in W, staticAt σ p y (sliceEvent A B) := by
  have hE := measurableSet_staticEvent hA hW hB
  rw [staticLaw, Measure.compProd_apply hE,
    lintegral_prod_symm' _ (Kernel.measurable_kernel_prodMk_left hE), ← lintegral_indicator hW]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ W
  · rw [indicator_of_mem hy, staticAt, Measure.compProd_apply (measurableSet_sliceEvent hA hB)]
    refine lintegral_congr fun x => ?_
    rw [Kernel.comap_apply]
    congr 1
    ext uv
    simp [staticEvent, sliceEvent, senderMark, hy]
  · rw [indicator_of_notMem hy]
    have he (x : Signal d) : Prod.mk (x, y) ⁻¹' staticEvent A W B = ∅ := by
      ext uv
      simp [staticEvent, hy]
    simp [he]

/-- Sender locality makes the probability of a sender event independent of `y`. -/
theorem staticAt_sender (σ : ℝ) (p : NonSignalingPolicy d) (y : Signal d)
    {A : Set (SenderMark d)} (hA : MeasurableSet A) :
    staticAt σ p y (sliceEvent A univ) = senderLaw σ p A := by
  rw [staticAt, Measure.compProd_apply (measurableSet_sliceEvent hA MeasurableSet.univ),
    senderLaw, Measure.compProd_apply hA]
  refine lintegral_congr fun x => ?_
  have hsec : Prod.mk x ⁻¹' sliceEvent A univ = Prod.fst ⁻¹' (Prod.mk x ⁻¹' A) := by
    ext uv
    simp [sliceEvent]
  rw [hsec, Kernel.comap_apply, senderKernel_apply, ← Measure.map_apply measurable_fst (measurable_prodMk_left hA)]
  exact congrArg (fun μ : Measure (Signal d) => μ (Prod.mk x ⁻¹' A)) (p.sender_local x y 0)

/-- Receiver locality factorizes the source restriction and the receiver event at a fixed observation. -/
theorem staticAt_source_receiver (σ : ℝ) (p : NonSignalingPolicy d) (y : Signal d)
    {I B : Set (Signal d)} (hI : MeasurableSet I) (hB : MeasurableSet B) :
    staticAt σ p y (sliceEvent (Prod.fst ⁻¹' I) B) = sourceLaw d σ I * receiverKernel p y B := by
  change (staticAt σ p y) (I ×ˢ (Prod.snd ⁻¹' B)) = _
  rw [staticAt, Measure.compProd_apply_prod hI (hB.preimage measurable_snd)]
  simp_rw [Kernel.comap_apply, ← Measure.map_apply measurable_snd hB, ← receiverKernel_apply p _ y]
  rw [setLIntegral_const, mul_comm]

theorem staticAt_receiver (σ : ℝ) (p : NonSignalingPolicy d) (y : Signal d)
    {B : Set (Signal d)} (hB : MeasurableSet B) :
    staticAt σ p y (sliceEvent univ B) = receiverKernel p y B := by
  simpa using staticAt_source_receiver σ p y MeasurableSet.univ hB

def receiverTail (radius : ℝ) : Set (Signal d) := {v | radius < ‖v‖}

theorem measurableSet_receiverTail (radius : ℝ) : MeasurableSet (receiverTail (d := d) radius) :=
  measurableSet_lt measurable_const (by fun_prop)

noncomputable def observationMass (W : Set (Signal d)) (ρ : Signal d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y in W, ρ y

noncomputable def receiverMass (p : NonSignalingPolicy d) (W B : Set (Signal d))
    (ρ : Signal d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y in W, ρ y * receiverKernel p y B

/-- Conditional static probability of a receiver event given a sender event. -/
noncomputable def conditionalStatic (σ : ℝ) (p : NonSignalingPolicy d) (y : Signal d)
    (A : Set (SenderMark d)) (B : Set (Signal d)) : ℝ≥0∞ :=
  staticAt σ p y (sliceEvent A B) / senderLaw σ p A

theorem conditionalStatic_le_one (σ : ℝ) (p : NonSignalingPolicy d) (y : Signal d)
    {A : Set (SenderMark d)} (hA : MeasurableSet A) (hpos : senderLaw σ p A ≠ 0) (B : Set (Signal d)) :
    conditionalStatic σ p y A B ≤ 1 := by
  unfold conditionalStatic
  have hs : sliceEvent A B ⊆ sliceEvent A univ := fun _ h => ⟨h.1, mem_univ _⟩
  calc
    _ ≤ staticAt σ p y (sliceEvent A univ) / senderLaw σ p A :=
      ENNReal.div_le_div_right (measure_mono (μ := staticAt σ p y) hs) (senderLaw σ p A)
    _ = 1 := by rw [staticAt_sender σ p y hA, ENNReal.div_self hpos (measure_ne_top _ _)]

/-- The pointwise inequality in `@drop`. The source restriction is kept until receiver locality is used. -/
theorem drop (σ : ℝ) (p : NonSignalingPolicy d) (y : Signal d) {A : Set (SenderMark d)}
    {I B : Set (Signal d)} (hI : MeasurableSet I) (hB : MeasurableSet B)
    (hAI : A ⊆ Prod.fst ⁻¹' I) :
    conditionalStatic σ p y A B ≤ sourceLaw d σ I * receiverKernel p y B / senderLaw σ p A := by
  unfold conditionalStatic
  have hs : sliceEvent A B ⊆ sliceEvent (Prod.fst ⁻¹' I) B := fun _ h => ⟨hAI h.1, h.2⟩
  rw [← staticAt_source_receiver σ p y hI hB]
  exact ENNReal.div_le_div_right (measure_mono (μ := staticAt σ p y) hs) (senderLaw σ p A)

theorem conditionalStatic_integral_le (σ : ℝ) (p : NonSignalingPolicy d) {A : Set (SenderMark d)}
    {I W B : Set (Signal d)} (hI : MeasurableSet I) (hB : MeasurableSet B)
    (hAI : A ⊆ Prod.fst ⁻¹' I) {ρ : Signal d → ℝ≥0∞} (hρ : Measurable ρ) :
    (∫⁻ y in W, ρ y * conditionalStatic σ p y A B) ≤
      (sourceLaw d σ I / senderLaw σ p A) * receiverMass p W B ρ := by
  have hm : Measurable (fun y => ρ y * receiverKernel p y B) := hρ.mul ((receiverKernel p).measurable_coe hB)
  rw [receiverMass, ← lintegral_const_mul _ hm]
  refine lintegral_mono fun y => (mul_le_mul_right (drop σ p y hI hB hAI) (ρ y)).trans_eq ?_
  simp only [div_eq_mul_inv]
  ac_rfl

end Journal.Localization

#print axioms Journal.Localization.staticLaw_staticEvent
#print axioms Journal.Localization.drop
#print axioms Journal.Localization.conditionalStatic_integral_le
