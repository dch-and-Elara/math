
import Gaussian.QuantumBornMeasure
import Gaussian.QuantumValueFinite
import Gaussian.QuantumTensorApproximation

namespace Journal.Gaussian

open MeasureTheory MeasureTheory.VectorMeasure ProbabilityTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace FiniteQuantumMeasurements

private noncomputable def signedBorn {d n : ℕ} (p : FiniteQuantumMeasurements d n)
    (xy : Signal d × Signal d) : SignedMeasure (Signal d × Signal d) :=
  (p.alice.outcome xy.1).prod (p.bob.outcome xy.2) (bornPairing n)

private theorem signedBorn_nonneg {d n : ℕ} (p : FiniteQuantumMeasurements d n)
    (xy : Signal d × Signal d) : 0 ≤[univ] p.signedBorn xy := by
  apply (VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ).mpr
  intro s hs _
  change 0 ≤ p.signedBorn xy s
  exact bornProduct_nonneg _ _ (p.alice.positive xy.1) (p.bob.positive xy.2) hs

/-- The positive Born measure is built from the local measurements themselves. -/
noncomputable def bornMeasure {d n : ℕ} (p : FiniteQuantumMeasurements d n)
    (xy : Signal d × Signal d) : Measure (Signal d × Signal d) :=
  (p.signedBorn xy).toMeasureOfZeroLE univ MeasurableSet.univ (p.signedBorn_nonneg xy)

theorem bornMeasure_rectangle {d n : ℕ} (p : FiniteQuantumMeasurements d n)
    (xy : Signal d × Signal d) (s t : Set (Signal d))
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    p.bornMeasure xy (s ×ˢ t) =
      ENNReal.ofReal (((p.alice.outcome xy.1 s) * (p.bob.outcome xy.2 t)).trace.re) := by
  let μ : VectorMeasure (Signal d) (QuantumCoordinates n) := p.alice.outcome xy.1
  let ν : VectorMeasure (Signal d) (QuantumCoordinates n) := p.bob.outcome xy.2
  let _ : IsFiniteMeasure μ.variation := matrixVectorMeasure_finiteVariation μ
  rw [bornMeasure, SignedMeasure.toMeasureOfZeroLE_apply _ _ _ (hs.prod ht),
    ← ENNReal.ofReal_eq_coe_nnreal, Set.univ_inter]
  change ENNReal.ofReal (μ.prod ν (bornPairing n) (s ×ˢ t)) = _
  rw [VectorMeasure.prod_apply (μ := μ) (ν := ν)]
  rfl

instance bornMeasure_probability {d n : ℕ} (p : FiniteQuantumMeasurements d n)
    (xy : Signal d × Signal d) : IsProbabilityMeasure (p.bornMeasure xy) where
  measure_univ := by
    rw [← Set.univ_prod_univ, p.bornMeasure_rectangle xy univ univ
      MeasurableSet.univ MeasurableSet.univ, p.alice_total, p.bob_total, mul_one, p.rho_trace]
    simp

theorem bornMeasure_measurable {d n : ℕ} (p : FiniteQuantumMeasurements d n) :
    Measurable p.bornMeasure := by
  refine Measure.measurable_of_measurable_coe p.bornMeasure ?_
  intro s hs
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
  | empty => simp [measurable_const]
  | basic S hS =>
      obtain ⟨s, hs, t, ht, rfl⟩ := hS
      have ha : Measurable (fun xy : Signal d × Signal d => p.alice.outcome xy.1 s) :=
        (p.alice.measurable_eval s hs).comp measurable_fst
      have hb : Measurable (fun xy : Signal d × Signal d => p.bob.outcome xy.2 t) :=
        (p.bob.measurable_eval t ht).comp measurable_snd
      simp_rw [p.bornMeasure_rectangle _ s t hs ht]
      apply Measurable.ennreal_ofReal
      apply Complex.continuous_re.measurable.comp
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.measurable_fun_sum _ (fun i _ => ?_)
      refine Finset.measurable_fun_sum _ (fun j _ => ?_)
      exact (ha.eval_matrix (i := i) (j := j)).mul (hb.eval_matrix (i := j) (j := i))
  | compl s hs ih =>
      simp_rw [measure_compl hs (measure_ne_top _ _), measure_univ]
      exact measurable_const.sub ih
  | iUnion f hfd hfm ihf =>
      simp_rw [measure_iUnion hfd hfm]
      exact Measurable.tsum ihf

/-- There is no additional realizability condition on the finite assemblage or
the measurable POVM: they always generate a measurable joint kernel. -/
noncomputable def toPolicy {d n : ℕ} (p : FiniteQuantumMeasurements d n) :
    FiniteQuantumPolicy d n where
  toFiniteQuantumMeasurements := p
  joint := ⟨p.bornMeasure, p.bornMeasure_measurable⟩
  born_rectangle x y := p.bornMeasure_rectangle (x, y)

end FiniteQuantumMeasurements

theorem FiniteQuantumPolicy.joint_eq_constructed {d n : ℕ} (p : FiniteQuantumPolicy d n) :
    p.joint = p.toFiniteQuantumMeasurements.toPolicy.joint := by
  symm
  apply p.joint_unique
  exact p.toFiniteQuantumMeasurements.toPolicy.born_rectangle

#print axioms FiniteQuantumMeasurements.bornMeasure_measurable
#print axioms FiniteQuantumMeasurements.toPolicy
#print axioms FiniteQuantumPolicy.joint_eq_constructed
#print axioms FiniteQuantumPolicy.sender_locality
#print axioms FiniteQuantumPolicy.receiver_locality
#print axioms nonsignalingValue_le_quantumValue
#print axioms quantumValue_le_deterministicValue
#print axioms policyCost_finite_of_moments
#print axioms real_values_nonnegative_ordered
#print axioms unitVector_finite_local_expectation_approx

end Journal.Gaussian
