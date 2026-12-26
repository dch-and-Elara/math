
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev Signal (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Transcript (d : ℕ) := (Signal d × Signal d) × (Signal d × Signal d)

/-- Coordinates of the transcript are ((source, observation), (sender, receiver)). -/
noncomputable def sourceLaw (d : ℕ) (σ : ℝ) : Measure (Signal d) :=
  (stdGaussian (Signal d)).map (fun x => σ • x)

instance sourceLaw_probability (d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (sourceLaw d σ) := by
  unfold sourceLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable (fun x : Signal d => σ • x)).aemeasurable).2 inferInstance

/-- Density of an isotropic, unit-covariance channel noise vector. -/
noncomputable def noiseLikelihood {d : ℕ} (n : Signal d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(‖n‖ ^ 2) / 2) / Real.sqrt (2 * Real.pi) ^ d)

theorem noiseLikelihood_measurable (d : ℕ) :
    Measurable (noiseLikelihood (d := d)) := by
  unfold noiseLikelihood
  fun_prop

/-- A static strategy with no signaling through the shared resource.
The two conditions concern the unconditional local marginals at every input. -/
structure NonSignalingPolicy (d : ℕ) where
  joint : Kernel (Signal d × Signal d) (Signal d × Signal d)
  probability : IsMarkovKernel joint
  sender_local : ∀ x y y',
    (joint (x, y)).map Prod.fst = (joint (x, y')).map Prod.fst
  receiver_local : ∀ x x' y,
    (joint (x, y)).map Prod.snd = (joint (x', y)).map Prod.snd

attribute [instance] NonSignalingPolicy.probability

/-- Actual law: reweight each static joint action by the Gaussian likelihood
of the observation given the sender action, as in r2 §1. -/
noncomputable def actualLaw {d : ℕ} (σ : ℝ) (policy : NonSignalingPolicy d) :
    Measure (Transcript d) :=
  (((sourceLaw d σ).prod volume).compProd policy.joint).withDensity
    (fun s => noiseLikelihood (s.1.2 - s.2.1))

/-- Original quadratic cost, with expectation evaluated under the physical law. -/
noncomputable def policyCost {d : ℕ} (σ t : ℝ) (policy : NonSignalingPolicy d) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal t * ENNReal.ofReal (‖s.2.1 - s.1.1‖ ^ 2) +
    ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2) ∂actualLaw σ policy

def FiniteActionMoments {d : ℕ} (σ : ℝ) (policy : NonSignalingPolicy d) : Prop :=
  (∫⁻ s, ENNReal.ofReal (‖s.2.1‖ ^ 2 + ‖s.2.2‖ ^ 2) ∂actualLaw σ policy) < ⊤

structure DeterministicPolicy (d : ℕ) where
  sender : Signal d → Signal d
  receiver : Signal d → Signal d
  sender_measurable : Measurable sender
  receiver_measurable : Measurable receiver

/-- A measurable deterministic pair induces a static nonsignaling policy. -/
noncomputable def DeterministicPolicy.toNonSignaling {d : ℕ}
    (p : DeterministicPolicy d) : NonSignalingPolicy d where
  joint := Kernel.deterministic (fun xy => (p.sender xy.1, p.receiver xy.2))
    ((p.sender_measurable.comp measurable_fst).prodMk (p.receiver_measurable.comp measurable_snd))
  probability := by infer_instance
  sender_local := by intro x y y'; simp [Kernel.deterministic_apply, Measure.map_dirac' measurable_fst]
  receiver_local := by intro x x' y; simp [Kernel.deterministic_apply, Measure.map_dirac' measurable_snd]

/-- Unrestricted nonsignaling infimum over finite-action-moment policies. -/
noncomputable def nonsignalingValue (d : ℕ) (σ t : ℝ) : ℝ≥0∞ :=
  ⨅ p : {p : NonSignalingPolicy d // FiniteActionMoments σ p}, policyCost σ t p.1

/-- The deterministic classical infimum. Averaging over seeds is needed to
identify this with the randomized classical infimum. -/
noncomputable def deterministicValue (d : ℕ) (σ t : ℝ) : ℝ≥0∞ :=
  ⨅ p : {p : DeterministicPolicy d // FiniteActionMoments σ p.toNonSignaling},
    policyCost σ t p.1.toNonSignaling

theorem nonsignalingValue_le_deterministicValue (d : ℕ) (σ t : ℝ) :
    nonsignalingValue d σ t ≤ deterministicValue d σ t := by
  apply le_iInf
  intro p
  let q : {q : NonSignalingPolicy d // FiniteActionMoments σ q} := ⟨p.1.toNonSignaling, p.2⟩
  change (⨅ r : {r : NonSignalingPolicy d // FiniteActionMoments σ r}, policyCost σ t r.1) ≤ policyCost σ t q.1
  exact iInf_le (fun r : {r : NonSignalingPolicy d // FiniteActionMoments σ r} => policyCost σ t r.1) q

#print axioms sourceLaw_probability
#print axioms nonsignalingValue_le_deterministicValue

end Journal.Gaussian
