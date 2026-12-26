import Replacement.Effort
import LinearControl.Physical

namespace Journal.Replacement

open Gaussian MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The source and sender coordinates of a deterministic physical transcript. -/
theorem actualLaw_map_source_sender (σ : ℝ) (p : DeterministicPolicy d) :
    (actualLaw σ p.toNonSignaling).map (fun q : Transcript d => (q.1.1, q.2.1)) =
      (sourceLaw d σ).map (fun x => (x, p.sender x)) := by
  let f (q : Transcript d) : Signal d × Signal d := (q.1.1, q.2.1)
  let g (x : Signal d) : Signal d × Signal d := (x, p.sender x)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := measurable_id.prodMk p.sender_measurable
  change (actualLaw σ p.toNonSignaling).map f = (sourceLaw d σ).map g
  ext A hA
  rw [Measure.map_apply hf hA, Measure.map_apply hg hA]
  have hi := LinearControl.deterministic_noise_lintegral p σ
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA |>.comp hf)
  change (∫⁻ q, A.indicator (fun _ => (1 : ℝ≥0∞)) (f q) ∂actualLaw σ p.toNonSignaling) =
    ∫⁻ x, ∫⁻ _ : Signal d, A.indicator (fun _ => (1 : ℝ≥0∞)) (g x) ∂sourceLaw d 1
      ∂sourceLaw d σ at hi
  simpa only [lintegral_const, measure_univ, mul_one, lintegral_indicator_const_comp hf hA,
    lintegral_indicator_const_comp hg hA, one_mul] using hi

/-- The signed source effort integral equals the physical transcript
integral on the same source event. -/
theorem effortGain_eq_actual (σ t : ℝ) (p : DeterministicPolicy d)
    {S : Set (Signal d)} (hS : MeasurableSet S) :
    effortGain σ t p.sender S =
      t * ∫ q : Transcript d in {q | q.1.1 ∈ S}, zeroGain q.2.1 q.1.1
        ∂actualLaw σ p.toNonSignaling := by
  let W : Set (Signal d × Signal d) := Prod.fst ⁻¹' S
  let f (q : Transcript d) : Signal d × Signal d := (q.1.1, q.2.1)
  let g (x : Signal d) : Signal d × Signal d := (x, p.sender x)
  let G (v : Signal d × Signal d) := zeroGain v.2 v.1
  have hW : MeasurableSet W := hS.preimage measurable_fst
  have hG : Measurable G := by unfold G zeroGain; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := measurable_id.prodMk p.sender_measurable
  have hmap := setIntegral_map (μ := actualLaw σ p.toNonSignaling) hW
    hG.aestronglyMeasurable hf.aemeasurable
  rw [actualLaw_map_source_sender σ p] at hmap
  have hsrc := setIntegral_map (μ := sourceLaw d σ) hW hG.aestronglyMeasurable hg.aemeasurable
  exact congrArg (t * ·) (hsrc.symm.trans hmap)

end Journal.Replacement
