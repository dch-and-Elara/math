import Comparison.Law
import Mathlib.Probability.Kernel.Composition.Prod

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Keep the source, observation and sender mark, and change only the
receiver output using its observation and old output. -/
def mapReceiverTranscript {d : ℕ} (f : Signal d × Signal d → Signal d)
    (s : Transcript d) : Transcript d :=
  (s.1, (s.2.1, f (s.1.2, s.2.2)))

@[fun_prop] theorem measurable_mapReceiverTranscript {d : ℕ} {f : Signal d × Signal d → Signal d}
    (hf : Measurable f) : Measurable (mapReceiverTranscript f) :=
  measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk (hf.comp Comparison.measurable_receiverMark))

private theorem measurable_localReceiverMap {d : ℕ} {f : Signal d × Signal d → Signal d}
    (hf : Measurable f) (y : Signal d) : Measurable (fun v : Signal d => f (y, v)) :=
  hf.comp (measurable_prodMk_left (x := y))

private noncomputable def receiverMappedKernel {d : ℕ} (p : NonSignalingPolicy d)
    (f : Signal d × Signal d → Signal d) : Kernel (Signal d × Signal d) (Signal d × Signal d) :=
  (Kernel.id ×ₖ p.joint).map (Prod.snd ∘ mapReceiverTranscript f)

private theorem receiverMappedKernel_apply {d : ℕ} (p : NonSignalingPolicy d)
    {f : Signal d × Signal d → Signal d} (hf : Measurable f) (xy : Signal d × Signal d) :
    receiverMappedKernel p f xy = (p.joint xy).map (fun uv => (uv.1, f (xy.2, uv.2))) := by
  have hm := measurable_snd.comp (measurable_mapReceiverTranscript hf)
  have hU : Measurable (fun uv : Signal d × Signal d => (uv.1, f (xy.2, uv.2))) :=
    measurable_fst.prodMk ((measurable_localReceiverMap hf xy.2).comp measurable_snd)
  ext S hS
  rw [receiverMappedKernel, Kernel.map_apply _ hm, Measure.map_apply hm hS,
    Kernel.id_prod_apply' _ _ (hm hS), Measure.map_apply hU hS]
  rfl

/-- Observation-dependent receiver postprocessing preserves both locality
conditions and the original observation and sender alphabets. -/
noncomputable def NonSignalingPolicy.mapReceiver {d : ℕ} (p : NonSignalingPolicy d)
    (f : Signal d × Signal d → Signal d) (hf : Measurable f) : NonSignalingPolicy d where
  joint := receiverMappedKernel p f
  probability :=
    Kernel.IsMarkovKernel.map _ (measurable_snd.comp (measurable_mapReceiverTranscript hf))
  sender_local := by
    intro x y y'
    have hU (z : Signal d) : Measurable (fun uv : Signal d × Signal d => (uv.1, f (z, uv.2))) :=
      measurable_fst.prodMk ((measurable_localReceiverMap hf z).comp measurable_snd)
    rw [receiverMappedKernel_apply p hf, receiverMappedKernel_apply p hf,
      Measure.map_map measurable_fst (hU y), Measure.map_map measurable_fst (hU y')]
    exact p.sender_local x y y'
  receiver_local := by
    intro x x' y
    have hV := measurable_localReceiverMap hf y
    have hU : Measurable (fun uv : Signal d × Signal d => (uv.1, f (y, uv.2))) :=
      measurable_fst.prodMk (hV.comp measurable_snd)
    rw [receiverMappedKernel_apply p hf, receiverMappedKernel_apply p hf,
      Measure.map_map measurable_snd hU, Measure.map_map measurable_snd hU]
    change (p.joint (x, y)).map ((fun v => f (y, v)) ∘ Prod.snd) =
      (p.joint (x', y)).map ((fun v => f (y, v)) ∘ Prod.snd)
    rw [← Measure.map_map hV measurable_snd, ← Measure.map_map hV measurable_snd, p.receiver_local]

theorem NonSignalingPolicy.mapReceiver_joint {d : ℕ} (p : NonSignalingPolicy d)
    {f : Signal d × Signal d → Signal d} (hf : Measurable f) (xy : Signal d × Signal d) :
    (p.mapReceiver f hf).joint xy = (p.joint xy).map (fun uv => (uv.1, f (xy.2, uv.2))) :=
  receiverMappedKernel_apply p hf xy

theorem NonSignalingPolicy.mapReceiver_senderMarginal {d : ℕ} (p : NonSignalingPolicy d)
    {f : Signal d × Signal d → Signal d} (hf : Measurable f) (x : Signal d) :
    (p.mapReceiver f hf).senderMarginal x = p.senderMarginal x := by
  unfold NonSignalingPolicy.senderMarginal
  rw [p.mapReceiver_joint hf]
  have hU : Measurable (fun uv : Signal d × Signal d => (uv.1, f (0, uv.2))) :=
    measurable_fst.prodMk ((measurable_localReceiverMap hf 0).comp measurable_snd)
  rw [Measure.map_map measurable_fst hU]
  rfl

end Journal.Gaussian

namespace Journal.Comparison

open Journal.Gaussian MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem senderLaw_mapReceiver {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d)
    {f : Signal d × Signal d → Signal d} (hf : Measurable f) :
    senderLaw σ (p.mapReceiver f hf) = senderLaw σ p := by
  unfold senderLaw
  have he : senderKernel (p.mapReceiver f hf) = senderKernel p := by
    ext x S hS
    rw [senderKernel_apply, senderKernel_apply, p.mapReceiver_senderMarginal hf]
  rw [he]

/-- Observation-dependent receiver postprocessing commutes with any
likelihood reweighting that depends only on the original sender mark. -/
theorem law_lintegral_mapReceiver {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d)
    {f : Signal d × Signal d → Signal d} (hf : Measurable f)
    {c : SenderMark d → Signal d} (hc : Measurable c)
    {g : Transcript d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ s, g s ∂law σ (p.mapReceiver f hf) c) =
      ∫⁻ s, g (mapReceiverTranscript f s) ∂law σ p c := by
  let F := mapReceiverTranscript f
  let W (s : Transcript d) := noiseLikelihood (noise c s)
  have hF : Measurable F := measurable_mapReceiverTranscript hf
  have hW : Measurable W := (noiseLikelihood_measurable d).comp (measurable_noise hc)
  have hWF (s : Transcript d) : W (F s) = W s := rfl
  let H (s : Transcript d) := W s * g s
  have hH : Measurable H := hW.mul hg
  have hcomp : Measurable (H ∘ F) := hH.comp hF
  change (∫⁻ s, g s ∂(staticLaw σ (p.mapReceiver f hf)).withDensity W) =
    ∫⁻ s, (g ∘ F) s ∂(staticLaw σ p).withDensity W
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hg,
    lintegral_withDensity_eq_lintegral_mul _ hW (hg.comp hF)]
  change (∫⁻ s, H s ∂staticLaw σ (p.mapReceiver f hf)) =
    ∫⁻ s, W s * g (F s) ∂staticLaw σ p
  refine Eq.trans (b := ∫⁻ s, (H ∘ F) s ∂staticLaw σ p) ?_ (lintegral_congr fun s => ?_)
  · change (∫⁻ s, H s ∂staticLaw σ (p.mapReceiver f hf)) =
      ∫⁻ s, (H ∘ F) s ∂staticLaw σ p
    rw [staticLaw, staticLaw, Measure.lintegral_compProd hH, Measure.lintegral_compProd hcomp]
    apply lintegral_congr
    intro xy
    have hU : Measurable (fun uv : Signal d × Signal d => (uv.1, f (xy.2, uv.2))) :=
      measurable_fst.prodMk ((hf.comp (measurable_prodMk_left (x := xy.2))).comp measurable_snd)
    rw [p.mapReceiver_joint hf]
    have hxy : Measurable (fun uv : Signal d × Signal d => H (xy, uv)) :=
      hH.comp (measurable_prodMk_left (x := xy))
    exact lintegral_map (μ := p.joint xy) hxy hU
  · change W (F s) * g (F s) = _
    rw [hWF]

theorem law_mapReceiver {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d)
    {f : Signal d × Signal d → Signal d} (hf : Measurable f)
    {c : SenderMark d → Signal d} (hc : Measurable c) :
    law σ (p.mapReceiver f hf) c = (law σ p c).map (mapReceiverTranscript f) := by
  ext S hS
  let g : Transcript d → ℝ≥0∞ := S.indicator 1
  have hg : Measurable g := measurable_const.indicator hS
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS]
  change (∫⁻ s, g s ∂law σ (p.mapReceiver f hf) c) =
    ∫⁻ s, g s ∂(law σ p c).map (mapReceiverTranscript f)
  rw [lintegral_map hg (measurable_mapReceiverTranscript hf)]
  exact law_lintegral_mapReceiver σ p hf hc hg

end Journal.Comparison

namespace Journal.Gaussian

open MeasureTheory
open scoped ENNReal

theorem actualLaw_mapReceiver {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d)
    {f : Signal d × Signal d → Signal d} (hf : Measurable f) :
    actualLaw σ (p.mapReceiver f hf) = (actualLaw σ p).map (mapReceiverTranscript f) := by
  rw [← Comparison.law_actual σ (p.mapReceiver f hf), ← Comparison.law_actual σ p]
  exact Comparison.law_mapReceiver σ p hf measurable_snd

#print axioms NonSignalingPolicy.mapReceiver_joint
#print axioms Comparison.senderLaw_mapReceiver
#print axioms Comparison.law_mapReceiver
#print axioms actualLaw_mapReceiver

end Journal.Gaussian
