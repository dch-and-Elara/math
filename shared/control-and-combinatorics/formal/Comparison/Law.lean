import Gaussian.NoiseLaw
import Mathlib.Probability.Kernel.Composition.MapComap

namespace Journal.Comparison

open Journal.Gaussian MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {d : ℕ}

abbrev SenderMark (d : ℕ) := Signal d × Signal d
abbrev ReceiverMark (d : ℕ) := Signal d × Signal d

def senderMark (s : Transcript d) : SenderMark d := (s.1.1, s.2.1)
def receiverMark (s : Transcript d) : ReceiverMark d := (s.1.2, s.2.2)
def receiverTranscript (s : Transcript d) : Signal d × ReceiverMark d :=
  (s.1.1, receiverMark s)

@[fun_prop] theorem measurable_senderMark : Measurable (senderMark (d := d)) := by
  unfold senderMark
  fun_prop

@[fun_prop] theorem measurable_receiverMark : Measurable (receiverMark (d := d)) := by
  unfold receiverMark
  fun_prop

@[fun_prop] theorem measurable_receiverTranscript : Measurable (receiverTranscript (d := d)) := by
  unfold receiverTranscript
  fun_prop

/-- The unchanged static law, with receiver input integrated against volume. -/
noncomputable def staticLaw (σ : ℝ) (p : NonSignalingPolicy d) : Measure (Transcript d) :=
  ((sourceLaw d σ).prod volume).compProd p.joint

def noise (c : SenderMark d → Signal d) (s : Transcript d) : Signal d :=
  s.1.2 - c (senderMark s)

@[fun_prop] theorem measurable_noise {c : SenderMark d → Signal d} (hc : Measurable c) :
    Measurable (noise c) := by
  unfold noise
  fun_prop

/-- Only the likelihood is changed. The sender output in the transcript is the
original mark, even when it is not the physical action fed to the channel. -/
noncomputable def law (σ : ℝ) (p : NonSignalingPolicy d) (c : SenderMark d → Signal d) :
    Measure (Transcript d) :=
  (staticLaw σ p).withDensity (fun s => noiseLikelihood (noise c s))

theorem law_actual (σ : ℝ) (p : NonSignalingPolicy d) :
    law σ p Prod.snd = actualLaw σ p := rfl

noncomputable def senderKernel (p : NonSignalingPolicy d) : Kernel (Signal d) (Signal d) :=
  (p.joint.comap (fun x => (x, 0)) (by fun_prop)).map Prod.fst

theorem senderKernel_apply (p : NonSignalingPolicy d) (x : Signal d) :
    senderKernel p x = p.senderMarginal x := by
  rw [senderKernel, Kernel.map_apply _ measurable_fst, Kernel.comap_apply]
  rfl

instance senderKernel_markov (p : NonSignalingPolicy d) : IsMarkovKernel (senderKernel p) := by
  constructor
  intro x
  rw [senderKernel_apply]
  infer_instance

noncomputable def senderLaw (σ : ℝ) (p : NonSignalingPolicy d) : Measure (SenderMark d) :=
  (sourceLaw d σ).compProd (senderKernel p)

instance senderLaw_probability (σ : ℝ) (p : NonSignalingPolicy d) :
    IsProbabilityMeasure (senderLaw σ p) := by
  unfold senderLaw
  infer_instance

def senderNoise (c : SenderMark d → Signal d) (s : Transcript d) : SenderMark d × Signal d :=
  (senderMark s, noise c s)

@[fun_prop] theorem measurable_senderNoise {c : SenderMark d → Signal d} (hc : Measurable c) :
    Measurable (senderNoise c) :=
  measurable_senderMark.prodMk (measurable_noise hc)

set_option maxHeartbeats 400000 in
/-- Sender locality leaves the original mark marginal intact and makes the
comparison noise independent and standard Gaussian. -/
theorem law_lintegral_senderNoise (σ : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c)
    {f : SenderMark d × Signal d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f (senderNoise c s) ∂law σ p c) =
      ∫⁻ z, f z ∂(senderLaw σ p).prod (sourceLaw d 1) := by
  let g : Transcript d → ℝ≥0∞ := fun s => noiseLikelihood (noise c s) * f (senderNoise c s)
  have hl : Measurable (fun s => noiseLikelihood (noise c s)) :=
    (noiseLikelihood_measurable d).comp (measurable_noise hc)
  have hm : Measurable (fun s => f (senderNoise c s)) := hf.comp (measurable_senderNoise hc)
  have hg : Measurable g := hl.mul hm
  rw [law, lintegral_withDensity_eq_lintegral_mul _ hl hm]
  change (∫⁻ s, g s ∂staticLaw σ p) = _
  rw [staticLaw, Measure.lintegral_compProd hg,
    lintegral_prod _ (hg.lintegral_kernel_prod_right' (κ := p.joint)).aemeasurable,
    lintegral_prod _ hf.aemeasurable, senderLaw,
    Measure.lintegral_compProd hf.lintegral_prod_right']
  refine lintegral_congr fun x => ?_
  simp_rw [senderKernel_apply]
  have harg : Measurable (fun yu : Signal d × Signal d => yu.1 - c (x, yu.2)) := by
    fun_prop
  have hpair : Measurable (fun yu : Signal d × Signal d => ((x, yu.2), yu.1 - c (x, yu.2))) :=
    (measurable_const.prodMk measurable_snd).prodMk harg
  have hgu : Measurable (fun yu : Signal d × Signal d =>
      noiseLikelihood (yu.1 - c (x, yu.2)) * f ((x, yu.2), yu.1 - c (x, yu.2))) :=
    ((noiseLikelihood_measurable d).comp harg).mul (hf.comp hpair)
  have ho (y : Signal d) : (∫⁻ uv, g ((x, y), uv) ∂p.joint (x, y)) =
      ∫⁻ u, noiseLikelihood (y - c (x, u)) * f ((x, u), y - c (x, u)) ∂p.senderMarginal x := by
    have hy : Measurable (fun u : Signal d =>
        noiseLikelihood (y - c (x, u)) * f ((x, u), y - c (x, u))) := by
      have hc' : Measurable (fun u : Signal d => c (x, u)) := by fun_prop
      have hn : Measurable (fun u : Signal d => y - c (x, u)) := measurable_const.sub hc'
      exact ((noiseLikelihood_measurable d).comp hn).mul (hf.comp (by fun_prop))
    have hmap := lintegral_map (μ := p.joint (x, y)) hy
      (measurable_fst : Measurable (Prod.fst : Signal d × Signal d → Signal d))
    rw [p.sender_local x y 0] at hmap
    exact (lintegral_congr fun _ => rfl).trans hmap.symm
  simp_rw [ho]
  rw [lintegral_lintegral_swap hgu.aemeasurable]
  refine lintegral_congr fun u => ?_
  have hu : Measurable (fun n => f ((x, u), n)) :=
    hf.comp (show Measurable (fun n : Signal d => ((x, u), n)) from
      measurable_const.prodMk measurable_id)
  rw [physical_noise_test hu]
  exact lintegral_sub_right_eq_self (μ := volume)
    (fun n => noiseLikelihood n * f ((x, u), n)) (c (x, u))

theorem law_map_senderNoise (σ : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) :
    (law σ p c).map (senderNoise c) = (senderLaw σ p).prod (sourceLaw d 1) := by
  ext S hS
  let f : SenderMark d × Signal d → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS]
  change (∫⁻ z, f z ∂(law σ p c).map (senderNoise c)) = _
  rw [lintegral_map hf (measurable_senderNoise hc)]
  exact law_lintegral_senderNoise σ p hc hf

theorem law_probability (σ : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) : IsProbabilityMeasure (law σ p c) := by
  refine ⟨?_⟩
  have h := congrArg (fun μ : Measure (SenderMark d × Signal d) => μ univ)
    (law_map_senderNoise σ p hc)
  simpa [Measure.map_apply (measurable_senderNoise hc) MeasurableSet.univ] using h

theorem law_map_senderMark (σ : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) :
    (law σ p c).map senderMark = senderLaw σ p := by
  rw [show (senderMark (d := d)) = Prod.fst ∘ senderNoise c from rfl,
    ← Measure.map_map measurable_fst (measurable_senderNoise hc), law_map_senderNoise σ p hc]
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem law_map_noise (σ : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) :
    (law σ p c).map (noise c) = sourceLaw d 1 := by
  rw [show noise c = Prod.snd ∘ senderNoise c from rfl,
    ← Measure.map_map measurable_snd (measurable_senderNoise hc), law_map_senderNoise σ p hc]
  rw [Measure.map_snd_prod, measure_univ, one_smul]

noncomputable def receiverKernel (p : NonSignalingPolicy d) : Kernel (Signal d) (Signal d) :=
  (p.joint.comap (fun y => (0, y)) (by fun_prop)).map Prod.snd

theorem receiverKernel_apply (p : NonSignalingPolicy d) (x y : Signal d) :
    receiverKernel p y = (p.joint (x, y)).map Prod.snd := by
  rw [receiverKernel, Kernel.map_apply _ measurable_snd, Kernel.comap_apply, p.receiver_local 0 x y]

instance receiverKernel_markov (p : NonSignalingPolicy d) : IsMarkovKernel (receiverKernel p) := by
  constructor
  intro y
  rw [receiverKernel_apply p 0 y]
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance

noncomputable def receiverBase (p : NonSignalingPolicy d) : Measure (ReceiverMark d) :=
  volume.compProd (receiverKernel p)

instance receiverBase_sfinite (p : NonSignalingPolicy d) : SFinite (receiverBase p) := by
  unfold receiverBase
  infer_instance

/-- Receiver locality factorizes the static marginal on source, observation
and receiver mark. It does not assert independence under the reweighted law. -/
theorem staticLaw_map_receiverTranscript (σ : ℝ) (p : NonSignalingPolicy d) :
    (staticLaw σ p).map receiverTranscript = (sourceLaw d σ).prod (receiverBase p) := by
  ext S hS
  let f : Signal d × ReceiverMark d → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS]
  change (∫⁻ z, f z ∂(staticLaw σ p).map receiverTranscript) =
    ∫⁻ z, f z ∂(sourceLaw d σ).prod (receiverBase p)
  have hft : Measurable (fun s => f (receiverTranscript s)) := hf.comp measurable_receiverTranscript
  rw [lintegral_map hf measurable_receiverTranscript, staticLaw,
    Measure.lintegral_compProd hft,
    lintegral_prod _ (hft.lintegral_kernel_prod_right'
      (κ := p.joint)).aemeasurable, lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hx : Measurable (fun z : ReceiverMark d => f (x, z)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [receiverBase, Measure.lintegral_compProd hx]
  refine lintegral_congr fun y => ?_
  have hy : Measurable (fun v : Signal d => f (x, y, v)) :=
    hx.comp (measurable_const.prodMk measurable_id)
  rw [receiverKernel_apply p x y, lintegral_map hy measurable_snd]
  exact lintegral_congr fun _ => rfl

#print axioms law_map_senderNoise
#print axioms staticLaw_map_receiverTranscript

end Journal.Comparison
