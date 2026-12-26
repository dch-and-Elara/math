
import Gaussian.QuantumBornKernel

namespace Journal.Gaussian

open MeasureTheory Set
open scoped ComplexOrder Matrix Matrix.Norms.Elementwise ENNReal

/-- The coefficient array of a pure bipartite vector, with Bob's index first. -/
abbrev BipartiteAmplitude (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

/-- From Alice's effect to the corresponding unnormalized state on Bob. -/
noncomputable def amplitudeSteer {m n : ℕ} (D : BipartiteAmplitude m n) :
    QuantumMatrix n →L[ℝ] QuantumMatrix m :=
  ({ toFun := fun A => D * Aᵀ * Dᴴ
     map_add' := by intro A B; simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
     map_smul' := by intro r A; simp [Matrix.transpose_smul] } :
    QuantumMatrix n →ₗ[ℝ] QuantumMatrix m).toContinuousLinearMap

@[simp] theorem amplitudeSteer_apply {m n : ℕ} (D : BipartiteAmplitude m n)
    (A : QuantumMatrix n) : amplitudeSteer D A = D * Aᵀ * Dᴴ := rfl

theorem amplitudeSteer_positive {m n : ℕ} (D : BipartiteAmplitude m n)
    {A : QuantumMatrix n} (hA : A.PosSemidef) :
    (amplitudeSteer D A).PosSemidef :=
  hA.transpose.mul_mul_conjTranspose_same D

/-- The reduced state's trace is the squared norm of its bipartite vector. -/
theorem amplitude_reduced_trace {m n : ℕ} (D : BipartiteAmplitude m n) :
    (D * Dᴴ).trace = ((∑ a : Fin m, ∑ b : Fin n, ‖D a b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

/-- Finite local POVMs and a normalized coefficient array produce the
finite assemblage. The outcomes may range over all Borel sets. -/
noncomputable def finitePureMeasurements {d m n : ℕ}
    (D : BipartiteAmplitude m n) (hD : ∑ a : Fin m, ∑ b : Fin n, ‖D a b‖ ^ 2 = 1)
    (A : LocalOperatorMeasure d n) (B : LocalOperatorMeasure d m)
    (hA : ∀ x, A.outcome x univ = 1) (hB : ∀ y, B.outcome y univ = 1) :
    FiniteQuantumMeasurements d m where
  rho := D * Dᴴ
  rho_positive := Matrix.posSemidef_self_mul_conjTranspose D
  rho_trace := by rw [amplitude_reduced_trace, hD]; exact Complex.ofReal_one
  alice :=
    { outcome := fun x => MeasureTheory.VectorMeasure.mapRangeL (amplitudeSteer D) (A.outcome x)
      positive := fun x s hs => amplitudeSteer_positive D (A.positive x s hs)
      measurable_eval := by
        intro s hs
        apply Measurable.of_eval_matrix
        intro i j
        have hmap : Measurable (fun x => D * (A.outcome x s)ᵀ * Dᴴ) := by
          apply Measurable.of_eval_matrix
          intro i' j'
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          exact Finset.measurable_fun_sum _ (fun k _ =>
            (Finset.measurable_fun_sum _ (fun l _ =>
              measurable_const.mul ((A.measurable_eval s hs).eval_matrix (i := k) (j := l)))).mul
              measurable_const)
        exact hmap.eval_matrix }
  bob := B
  alice_total := by
    intro x
    change amplitudeSteer D (A.outcome x univ) = D * Dᴴ
    rw [hA, amplitudeSteer_apply, Matrix.transpose_one, Matrix.mul_one]
  bob_total := hB

theorem finitePureMeasurements_born_rectangle {d m n : ℕ}
    (D : BipartiteAmplitude m n) (hD : ∑ a : Fin m, ∑ b : Fin n, ‖D a b‖ ^ 2 = 1)
    (A : LocalOperatorMeasure d n) (B : LocalOperatorMeasure d m)
    (hA : ∀ x, A.outcome x univ = 1) (hB : ∀ y, B.outcome y univ = 1)
    (x y : Signal d) (s t : Set (Signal d)) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (finitePureMeasurements D hD A B hA hB).toPolicy.joint (x, y) (s ×ˢ t) =
      ENNReal.ofReal ((D * (A.outcome x s)ᵀ * Dᴴ * B.outcome y t).trace.re) :=
  (finitePureMeasurements D hD A B hA hB).toPolicy.born_rectangle x y s t hs ht

#print axioms amplitudeSteer_positive
#print axioms amplitude_reduced_trace
#print axioms finitePureMeasurements
#print axioms finitePureMeasurements_born_rectangle

end Journal.Gaussian
