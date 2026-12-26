
import Gaussian.GaussianModel
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.VectorMeasure.Basic

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Elementwise ComplexOrder

abbrev QuantumMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Countably additive operator measure on the Borel signal space,
positive on every Borel set and measurable in the local input. -/
structure LocalOperatorMeasure (d n : ℕ) where
  outcome : Signal d → VectorMeasure (Signal d) (QuantumMatrix n)
  positive : ∀ x s, MeasurableSet s → (outcome x s).PosSemidef
  measurable_eval : ∀ s, MeasurableSet s → Measurable (fun x => outcome x s)

/-- Alice's assemblage has the same total density at each x. Bob's POVM
has total identity at each y. -/
structure FiniteQuantumMeasurements (d n : ℕ) where
  rho : QuantumMatrix n
  rho_positive : rho.PosSemidef
  rho_trace : rho.trace = 1
  alice : LocalOperatorMeasure d n
  bob : LocalOperatorMeasure d n
  alice_total : ∀ x, alice.outcome x univ = rho
  bob_total : ∀ y, bob.outcome y univ = 1

/-- The kernel realizes the Born rule on all Borel rectangles. Normalization
and both locality laws are consequences of this rule. -/
structure FiniteQuantumPolicy (d n : ℕ) extends FiniteQuantumMeasurements d n where
  joint : Kernel (Signal d × Signal d) (Signal d × Signal d)
  born_rectangle : ∀ x y s t, MeasurableSet s → MeasurableSet t →
    joint (x, y) (s ×ˢ t) =
      ENNReal.ofReal (((alice.outcome x s) * (bob.outcome y t)).trace.re)

namespace FiniteQuantumPolicy

instance joint_isMarkov {d n : ℕ} (p : FiniteQuantumPolicy d n) :
    IsMarkovKernel p.joint where
  isProbabilityMeasure xy := by
    rcases xy with ⟨x, y⟩
    refine ⟨?_⟩
    rw [← Set.univ_prod_univ,
      p.born_rectangle x y univ univ MeasurableSet.univ MeasurableSet.univ,
      p.alice_total, p.bob_total, mul_one, p.rho_trace]
    simp

theorem sender_marginal_apply {d n : ℕ} (p : FiniteQuantumPolicy d n)
    (x y : Signal d) {s : Set (Signal d)} (hs : MeasurableSet s) :
    ((p.joint (x, y)).map Prod.fst) s = ENNReal.ofReal (p.alice.outcome x s).trace.re := by
  rw [Measure.map_apply measurable_fst hs]
  rw [show Prod.fst ⁻¹' s = s ×ˢ (univ : Set (Signal d)) by ext z; simp]
  rw [p.born_rectangle x y s univ hs MeasurableSet.univ, p.bob_total, mul_one]

theorem receiver_marginal_apply {d n : ℕ} (p : FiniteQuantumPolicy d n)
    (x y : Signal d) {s : Set (Signal d)} (hs : MeasurableSet s) :
    ((p.joint (x, y)).map Prod.snd) s =
      ENNReal.ofReal (p.rho * p.bob.outcome y s).trace.re := by
  rw [Measure.map_apply measurable_snd hs]
  rw [show Prod.snd ⁻¹' s = (univ : Set (Signal d)) ×ˢ s by ext z; simp]
  rw [p.born_rectangle x y univ s MeasurableSet.univ hs, p.alice_total]

theorem sender_locality {d n : ℕ} (p : FiniteQuantumPolicy d n) (x y y' : Signal d) :
    (p.joint (x, y)).map Prod.fst = (p.joint (x, y')).map Prod.fst := by
  ext s hs
  rw [p.sender_marginal_apply x y hs, p.sender_marginal_apply x y' hs]

theorem receiver_locality {d n : ℕ} (p : FiniteQuantumPolicy d n) (x x' y : Signal d) :
    (p.joint (x, y)).map Prod.snd = (p.joint (x', y)).map Prod.snd := by
  ext s hs
  rw [p.receiver_marginal_apply x y hs, p.receiver_marginal_apply x' y hs]

/-- The original static NS kernel and hence the original physical cost. -/
def toNonSignaling {d n : ℕ} (p : FiniteQuantumPolicy d n) : NonSignalingPolicy d :=
  ⟨p.joint, inferInstance, p.sender_locality, p.receiver_locality⟩

/-- Any two kernels satisfying the same rectangle rule are the same. -/
theorem joint_unique {d n : ℕ} (p : FiniteQuantumPolicy d n)
    (k : Kernel (Signal d × Signal d) (Signal d × Signal d))
    (hk : ∀ x y s t, MeasurableSet s → MeasurableSet t →
      k (x, y) (s ×ˢ t) =
        ENNReal.ofReal (((p.alice.outcome x s) * (p.bob.outcome y t)).trace.re)) :
    k = p.joint := by
  ext xy S hS
  rcases xy with ⟨x, y⟩
  have heq : p.joint (x, y) = k (x, y) := by
    apply Measure.ext_prod
    intro s t hs ht
    rw [hk x y s t hs ht, p.born_rectangle x y s t hs ht]
  rw [← heq]

end FiniteQuantumPolicy

/-- Every measurable deterministic strategy is a dimension-one quantum
strategy with identical static kernel. -/
noncomputable def DeterministicPolicy.toFiniteQuantum {d : ℕ}
    (p : DeterministicPolicy d) : FiniteQuantumPolicy d 1 where
  rho := 1
  rho_positive := Matrix.PosSemidef.one
  rho_trace := by simp
  alice :=
    { outcome := fun x => VectorMeasure.dirac (p.sender x) 1
      positive := by
        intro x s hs
        by_cases h : p.sender x ∈ s
        · simpa [VectorMeasure.dirac_apply_of_mem hs h] using
            (Matrix.PosSemidef.one : (1 : QuantumMatrix 1).PosSemidef)
        · simpa [VectorMeasure.dirac_apply_of_notMem h] using
            (Matrix.PosSemidef.zero : (0 : QuantumMatrix 1).PosSemidef)
      measurable_eval := by
        intro s hs
        have heq : (fun x => VectorMeasure.dirac (p.sender x) (1 : QuantumMatrix 1) s) =
            (p.sender ⁻¹' s).indicator (fun _ => (1 : QuantumMatrix 1)) := by
          funext x
          by_cases h : p.sender x ∈ s <;>
            simp [Set.indicator, h, VectorMeasure.dirac_apply_of_mem, hs]
        rw [heq]
        exact measurable_const.indicator (p.sender_measurable hs) }
  bob :=
    { outcome := fun y => VectorMeasure.dirac (p.receiver y) 1
      positive := by
        intro y s hs
        by_cases h : p.receiver y ∈ s
        · simpa [VectorMeasure.dirac_apply_of_mem hs h] using
            (Matrix.PosSemidef.one : (1 : QuantumMatrix 1).PosSemidef)
        · simpa [VectorMeasure.dirac_apply_of_notMem h] using
            (Matrix.PosSemidef.zero : (0 : QuantumMatrix 1).PosSemidef)
      measurable_eval := by
        intro s hs
        have heq : (fun y => VectorMeasure.dirac (p.receiver y) (1 : QuantumMatrix 1) s) =
            (p.receiver ⁻¹' s).indicator (fun _ => (1 : QuantumMatrix 1)) := by
          funext y
          by_cases h : p.receiver y ∈ s <;>
            simp [Set.indicator, h, VectorMeasure.dirac_apply_of_mem, hs]
        rw [heq]
        exact measurable_const.indicator (p.receiver_measurable hs) }
  alice_total := by intro x; simp
  bob_total := by intro y; simp
  joint := p.toNonSignaling.joint
  born_rectangle := by
    intro x y s t hs ht
    change Measure.dirac (p.sender x, p.receiver y) (s ×ˢ t) = _
    rw [Measure.dirac_apply' _ (hs.prod ht)]
    by_cases ha : p.sender x ∈ s <;> by_cases hb : p.receiver y ∈ t <;>
      simp [ha, hb, Set.indicator, hs, ht, VectorMeasure.dirac_apply_of_mem]

@[simp] theorem DeterministicPolicy.toFiniteQuantum_toNonSignaling {d : ℕ}
    (p : DeterministicPolicy d) : p.toFiniteQuantum.toNonSignaling = p.toNonSignaling := by
  cases p
  rfl

/-- Infimum over all finite matrix orders and all finite-cost-moment
admissible strategies, retaining the original cost functional. -/
noncomputable def quantumValue (d : ℕ) (σ t : ℝ) : ℝ≥0∞ :=
  ⨅ n : ℕ, ⨅ p : {p : FiniteQuantumPolicy d n // FiniteActionMoments σ p.toNonSignaling},
    policyCost σ t p.1.toNonSignaling

theorem nonsignalingValue_le_quantumValue (d : ℕ) (σ t : ℝ) :
    nonsignalingValue d σ t ≤ quantumValue d σ t := by
  apply le_iInf
  intro n
  apply le_iInf
  intro p
  let q : {q : NonSignalingPolicy d // FiniteActionMoments σ q} :=
    ⟨p.1.toNonSignaling, p.2⟩
  change (⨅ r : {r : NonSignalingPolicy d // FiniteActionMoments σ r}, policyCost σ t r.1) ≤
    policyCost σ t q.1
  exact iInf_le (fun r : {r : NonSignalingPolicy d // FiniteActionMoments σ r} =>
    policyCost σ t r.1) q

theorem quantumValue_le_deterministicValue (d : ℕ) (σ t : ℝ) :
    quantumValue d σ t ≤ deterministicValue d σ t := by
  apply le_iInf
  intro p
  let q : {q : FiniteQuantumPolicy d 1 // FiniteActionMoments σ q.toNonSignaling} :=
    ⟨p.1.toFiniteQuantum, by simpa using p.2⟩
  have hcost : quantumValue d σ t ≤ policyCost σ t q.1.toNonSignaling :=
    (iInf_le _ 1).trans (iInf_le
      (fun r : {r : FiniteQuantumPolicy d 1 // FiniteActionMoments σ r.toNonSignaling} =>
        policyCost σ t r.1.toNonSignaling) q)
  simpa [q] using hcost

/-- The strict Gaussian trichotomy with the actual three strategy infima. -/
def GaussianTrichotomyTarget : Prop :=
  ∃ σ₀ > (1 : ℝ) / 2, ∀ σ > σ₀, ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
    nonsignalingValue 4 σ t < quantumValue 4 σ t ∧
      quantumValue 4 σ t < deterministicValue 4 σ t

/-- The same trichotomy with one fixed full-rank five-dimensional receiver
density witnessing the quantum improvement. -/
def GaussianTrichotomyFixedFiveTarget : Prop :=
  ∃ ρ : QuantumMatrix 5, ρ.PosDef ∧ ∃ σ₀ > (1 : ℝ) / 2,
    ∀ σ > σ₀, ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
      nonsignalingValue 4 σ t < quantumValue 4 σ t ∧
        ∃ p : FiniteQuantumPolicy 4 5, p.rho = ρ ∧
          FiniteActionMoments σ p.toNonSignaling ∧
            policyCost σ t p.toNonSignaling < deterministicValue 4 σ t

#print axioms FiniteQuantumPolicy.sender_locality
#print axioms FiniteQuantumPolicy.receiver_locality
#print axioms nonsignalingValue_le_quantumValue
#print axioms quantumValue_le_deterministicValue

end Journal.Gaussian
