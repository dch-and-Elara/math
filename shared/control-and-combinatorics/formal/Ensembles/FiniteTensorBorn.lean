
import Ensembles.FinitePureAssembly
import Gaussian.QuantumTensorApproximation
import Mathlib.LinearAlgebra.TensorProduct.Matrix

namespace Journal.Gaussian

open scoped ComplexOrder Matrix Matrix.Norms.Elementwise TensorProduct InnerProductSpace Kronecker

/-- Expanding the reduced-state trace gives the tensor-product quadratic form
in orthonormal coordinates. -/
theorem amplitude_trace_eq_tensor_form {m n : ℕ} (D : BipartiteAmplitude m n)
    (A : QuantumMatrix n) (B : QuantumMatrix m) :
    (D * Aᵀ * Dᴴ * B).trace =
      star (fun ij : Fin n × Fin m => D ij.2 ij.1) ⬝ᵥ
        ((A ⊗ₖ B) *ᵥ (fun ij : Fin n × Fin m => D ij.2 ij.1)) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Matrix.kronecker_apply,
    Pi.star_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ l : Fin m, ∑ j : Fin m, ∑ i : Fin n, ∑ k : Fin n,
        D j k * A i k * star (D l i) * B l j := by rw [Finset.sum_comm]
    _ = ∑ l : Fin m, ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n,
        D j k * A i k * star (D l i) * B l j := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin n, ∑ l : Fin m, ∑ j : Fin m, ∑ k : Fin n,
        D j k * A i k * star (D l i) * B l j := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring

section Coordinates

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {m n : ℕ}

/-- Bob-first amplitude of a vector in a finite local tensor basis. -/
noncomputable def tensorAmplitude (e : OrthonormalBasis (Fin n) ℂ E)
    (f : OrthonormalBasis (Fin m) ℂ F) (ψ : E ⊗[ℂ] F) : BipartiteAmplitude m n :=
  fun j i => (e.tensorProduct f).repr ψ (i, j)

theorem tensorAmplitude_norm (e : OrthonormalBasis (Fin n) ℂ E)
    (f : OrthonormalBasis (Fin m) ℂ F) {ψ : E ⊗[ℂ] F} (hψ : ‖ψ‖ = 1) :
    ∑ a : Fin m, ∑ b : Fin n, ‖tensorAmplitude e f ψ a b‖ ^ 2 = 1 := by
  calc
    _ = ∑ i : Fin n, ∑ j : Fin m, ‖(e.tensorProduct f).repr ψ (i, j)‖ ^ 2 := Finset.sum_comm
    _ = ∑ ij : Fin n × Fin m, ‖(e.tensorProduct f).repr ψ ij‖ ^ 2 :=
      (Fintype.sum_prod_type (fun ij : Fin n × Fin m => ‖(e.tensorProduct f).repr ψ ij‖ ^ 2)).symm
    _ = 1 := by rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, hψ, one_pow]

/-- Ordinary tensor-product expectation is exactly the finite assemblage
Born trace. No commutation or rank restriction is imposed on the effects. -/
theorem tensorExpectation_eq_reduced_trace
    (e : OrthonormalBasis (Fin n) ℂ E) (f : OrthonormalBasis (Fin m) ℂ F)
    (ψ : E ⊗[ℂ] F) (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    let D := tensorAmplitude e f ψ
    ⟪ψ, TensorProduct.mapL A B ψ⟫_ℂ =
      (D * (A.toLinearMap.toMatrix e.toBasis e.toBasis)ᵀ * Dᴴ *
        (B.toLinearMap.toMatrix f.toBasis f.toBasis)).trace := by
  dsimp only
  rw [amplitude_trace_eq_tensor_form]
  let b := e.tensorProduct f
  have hm : (TensorProduct.mapL A B).toLinearMap.toMatrix b.toBasis b.toBasis =
      (A.toLinearMap.toMatrix e.toBasis e.toBasis) ⊗ₖ
      (B.toLinearMap.toMatrix f.toBasis f.toBasis) := by
    rw [TensorProduct.toLinearMap_mapL]
    exact TensorProduct.toMatrix_map e.toBasis f.toBasis e.toBasis f.toBasis
      A.toLinearMap B.toLinearMap
  calc
    _ = ⟪b.repr ψ, b.repr (TensorProduct.mapL A B ψ)⟫_ℂ :=
      (b.repr.inner_map_map _ _).symm
    _ = _ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      conv_lhs => rw [dotProduct_comm]
      let z : Fin n × Fin m → ℂ := b.toBasis.repr ψ
      let w : Fin n × Fin m → ℂ := b.toBasis.repr ((TensorProduct.mapL A B) ψ)
      let M := (A.toLinearMap.toMatrix e.toBasis e.toBasis) ⊗ₖ
        (B.toLinearMap.toMatrix f.toBasis f.toBasis)
      have hm' : (TensorProduct.mapL A B).toLinearMap.toMatrix b.toBasis b.toBasis = M := hm
      have hz : M *ᵥ z = w :=
        hm' ▸ (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis (TensorProduct.mapL A B).toLinearMap ψ)
      change star z ⬝ᵥ w = star z ⬝ᵥ (M *ᵥ z)
      exact congrArg (fun a => star z ⬝ᵥ a) hz.symm

end Coordinates

#print axioms amplitude_trace_eq_tensor_form
#print axioms tensorAmplitude_norm
#print axioms tensorExpectation_eq_reduced_trace

end Journal.Gaussian
