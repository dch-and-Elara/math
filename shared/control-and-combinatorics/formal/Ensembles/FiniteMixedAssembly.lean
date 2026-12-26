import Ensembles.RectangleApproximation

namespace Journal.Gaussian

open MeasureTheory Set UniformSpace
open scoped ComplexOrder Matrix Matrix.Norms.Elementwise ENNReal TensorProduct InnerProductSpace

noncomputable def mixedSteer {ι : Type*} [Fintype ι] {m n : ℕ}
    (w : ι → ℝ) (D : ι → BipartiteAmplitude m n) : QuantumMatrix n →L[ℝ] QuantumMatrix m :=
  ∑ i, w i • amplitudeSteer (D i)

@[simp] theorem mixedSteer_apply {ι : Type*} [Fintype ι] {m n : ℕ}
    (w : ι → ℝ) (D : ι → BipartiteAmplitude m n) (A : QuantumMatrix n) :
    mixedSteer w D A = ∑ i, w i • amplitudeSteer (D i) A := by
  simp [mixedSteer]

theorem mixedSteer_positive {ι : Type*} [Fintype ι] {m n : ℕ}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (D : ι → BipartiteAmplitude m n)
    {A : QuantumMatrix n} (hA : A.PosSemidef) :
    (mixedSteer w D A).PosSemidef := by
  rw [mixedSteer_apply]
  exact Matrix.posSemidef_sum _ fun i _ => (amplitudeSteer_positive (D i) hA).smul (hw i)

/-- Finite mixing with a common Bob POVM uses a single assemblage on that
same finite-dimensional space. -/
noncomputable def finiteMixedMeasurements {ι : Type*} [Fintype ι] {d m n : ℕ}
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (D : ι → BipartiteAmplitude m n)
    (hD : ∀ i, ∑ a : Fin m, ∑ b : Fin n, ‖D i a b‖ ^ 2 = 1)
    (A : LocalOperatorMeasure d n) (B : LocalOperatorMeasure d m)
    (hA : ∀ x, A.outcome x univ = 1) (hB : ∀ y, B.outcome y univ = 1) :
    FiniteQuantumMeasurements d m where
  rho := mixedSteer w D 1
  rho_positive := mixedSteer_positive hw D Matrix.PosSemidef.one
  rho_trace := by
    rw [mixedSteer_apply, Matrix.trace_sum]
    simp only [amplitudeSteer_apply, Matrix.transpose_one, Matrix.mul_one, Matrix.trace_smul,
      amplitude_reduced_trace, hD, Complex.ofReal_one, Complex.real_smul, mul_one,
      ← Complex.ofReal_sum, hw1]
  alice :=
    { outcome := fun x => MeasureTheory.VectorMeasure.mapRangeL (mixedSteer w D) (A.outcome x)
      positive := fun x s hs => mixedSteer_positive hw D (A.positive x s hs)
      measurable_eval := by
        intro s hs
        exact (mixedSteer w D).continuous.measurable.comp (A.measurable_eval s hs) }
  bob := B
  alice_total := by
    intro x
    change mixedSteer w D (A.outcome x univ) = mixedSteer w D 1
    rw [hA]
  bob_total := hB

theorem finiteMixedMeasurements_born_rectangle {ι : Type*} [Fintype ι] {d m n : ℕ}
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (D : ι → BipartiteAmplitude m n)
    (hD : ∀ i, ∑ a : Fin m, ∑ b : Fin n, ‖D i a b‖ ^ 2 = 1)
    (A : LocalOperatorMeasure d n) (B : LocalOperatorMeasure d m)
    (hA : ∀ x, A.outcome x univ = 1) (hB : ∀ y, B.outcome y univ = 1)
    (x y : Signal d) {s t : Set (Signal d)} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (finiteMixedMeasurements w hw hw1 D hD A B hA hB).toPolicy.joint (x, y) (s ×ˢ t) =
      ENNReal.ofReal (∑ i, w i * ((amplitudeSteer (D i) (A.outcome x s)) *
        (B.outcome y t)).trace.re) := by
  rw [(finiteMixedMeasurements w hw hw1 D hD A B hA hB).toPolicy.born_rectangle x y s t hs ht]
  change ENNReal.ofReal (bornPairing m (mixedSteer w D (A.outcome x s)) (B.outcome y t)) = _
  rw [mixedSteer_apply]
  let T : QuantumMatrix m →L[ℝ] ℝ := (bornPairing m).flip (B.outcome y t)
  change ENNReal.ofReal (T (∑ i, w i • amplitudeSteer (D i) (A.outcome x s))) = _
  rw [map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  rfl

#print axioms finiteMixedMeasurements
#print axioms finiteMixedMeasurements_born_rectangle

end Journal.Gaussian
