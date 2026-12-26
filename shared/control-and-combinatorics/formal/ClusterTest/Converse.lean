import ClusterTest.Asymptotic
import Localization.Bounds
import Gaussian.RareRate

namespace Journal.ClusterTest

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Comparison Journal.Localization
open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {d : ℕ}

/-- On a source event whose deterministic sender is discarded by clipping,
its actual tracking cost is part of the coarse discarded tracking term. -/
theorem trackingOn_le_discardedTracking (σ α h : ℝ) (p : DeterministicPolicy d)
    {A : Set (Signal d)} (hA : MeasurableSet A)
    (hclip : ∀ x ∈ A, h < ‖p.sender x - α • x‖) :
    trackingOn σ p A ≤ discardedTracking σ α h p.toNonSignaling := by
  classical
  let S : Set (Transcript d) := {s | s.1.1 ∈ A}
  let D : Set (Transcript d) := (retained α h)ᶜ
  let f : Transcript d → ℝ≥0∞ := fun s => ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2)
  have hS : MeasurableSet S := hA.preimage (measurable_fst.comp measurable_fst)
  have hD : MeasurableSet D := (measurableSet_retained α h).compl
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ s in S, f s ∂actualLaw σ p.toNonSignaling) ≤
    ∫⁻ s in D, f s ∂actualLaw σ p.toNonSignaling
  rw [← lintegral_indicator hS, ← lintegral_indicator hD,
    p.actualLaw_lintegral σ (hf.indicator hS), p.actualLaw_lintegral σ (hf.indicator hD)]
  refine lintegral_mono fun x => lintegral_mono fun y => ?_
  let s : Transcript d := ((x, y), (p.sender x, p.receiver y))
  change noiseLikelihood (y - p.sender x) * S.indicator f s ≤
    noiseLikelihood (y - p.sender x) * D.indicator f s
  by_cases hx : x ∈ A
  · have hs : s ∈ S := hx
    have hd : s ∈ D := not_le_of_gt (hclip x hx)
    rw [indicator_of_mem hs, indicator_of_mem hd]
  · rw [indicator_of_notMem (show s ∉ S from hx), mul_zero]
    exact zero_le

/-- Apply the intermediate-distance exclusion with the paper's rare mass
scale and the actual discarded tracking term from the clipping comparison. -/
theorem eventually_no_intermediate_distance_of_discardedTracking
    (d : ℕ) (σ : ℝ) {ε ρ ξ η K : ℝ} (hρ : 2 * ρ < ε) (hK : 0 < K)
    (hgap : (1 - ε / 2 + ρ) ^ 2 + ξ + η < 1) :
    ∀ᶠ t in cheapLimit, ∀ (p : DeterministicPolicy d) (A B : Set (Signal d))
      (a b : Signal d) (α h : ℝ),
      MeasurableSet A → MeasurableSet B →
      (∀ x ∈ A ∪ B, h < ‖p.sender x - α • x‖) →
      (∀ x ∈ A, dist (p.sender x) a ≤ ρ * observationScale t) →
      (∀ x ∈ B, dist (p.sender x) b ≤ ρ * observationScale t) →
      ENNReal.ofReal (rareMassScale σ t * t ^ ξ) ≤ min (sourceLaw d σ A) (sourceLaw d σ B) →
      (let q := (senderLaw σ p.toNonSignaling).real (discarded α h)
       q ≤ rareMassScale σ t * t ^ (-η) ∧ discardedTracking σ α h p.toNonSignaling ≤
          ENNReal.ofReal (K * t * q * (observationScale t) ^ 2)) →
      dist a b < ε * observationScale t ∨ (2 - ε) * observationScale t < dist a b := by
  filter_upwards [eventually_no_intermediate_distance d σ hρ hK hgap,
    observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with t hexclude hR
  intro p A B a b α h hA hB hclip ha hb hmass hcoarse
  let q := (senderLaw σ p.toNonSignaling).real (discarded α h)
  have hP : 0 < rareMassScale σ t := sourceMass_pos σ hR
  have hq : 0 ≤ q := measureReal_nonneg
  exact hexclude p A B a b (rareMassScale σ t) q hA hB hP hq ha hb hmass hcoarse.1
    ((trackingOn_le_discardedTracking σ α h p (hA.union hB) hclip).trans hcoarse.2)

#print axioms eventually_no_intermediate_distance_of_discardedTracking

end Journal.ClusterTest
