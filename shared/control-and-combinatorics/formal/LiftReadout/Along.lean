import LiftReadout.Moments
namespace Journal.LiftReadout
open Matrix Journal.Shorting Journal.KernelBound Journal.Testing Journal.Gaussian
open MeasureTheory MeasureTheory.VectorMeasure Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace
noncomputable section

variable {d n : ℕ}
set_option maxHeartbeats 220000
set_option maxRecDepth 8192

theorem component_along (a : FiniteQuantumMeasurements d n) {B : ℝ} (hB : 0 ≤ B)
    (e z : Signal d) :
    directional (fun j => e j) (component a B z) =
      operatorMoment (a.bob.outcome z) (along B e) := by
  let μ : VectorMeasure (Signal d) (QuantumCoordinates n) := a.bob.outcome z
  let _ : IsFiniteMeasure μ.variation := matrixVectorMeasure_finiteVariation μ
  let f (j : Fin d) (v : Signal d) := e j • coord B j v
  have hi (j : Fin d) (_ : j ∈ Finset.univ) : μ.Integrable (f j) := by
    have h : μ.Integrable (coord B j) := Integrable.of_bound (coord_meas B j).aestronglyMeasurable B
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using coord_bound hB j x)
    exact MeasureTheory.Integrable.const_mul (show MeasureTheory.Integrable (coord B j) μ.variation from h) (e j)
  have he : along B e = fun v => ∑ j, f j v := by
    funext v
    rw [along,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm,dotProduct]
    rfl
  rw [he]
  have hs : (∫ᵛ x, ∑ j, f j x ∂•μ : QuantumCoordinates n) =
      ∑ j, e j • (∫ᵛ x, coord B j x ∂•μ : QuantumCoordinates n) := by
    rw [VectorMeasure.integral_finsetSum _ hi]
    exact Finset.sum_congr rfl (fun j _ => VectorMeasure.integral_fun_smul _ _ _ _)
  unfold directional component operatorMoment
  exact hs.symm

#print axioms component_along
end
end Journal.LiftReadout
