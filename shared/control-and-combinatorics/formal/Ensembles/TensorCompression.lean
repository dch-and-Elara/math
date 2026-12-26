
import Gaussian.QuantumBornKernel
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Topology.Algebra.LinearMapCompletion

namespace Journal.Gaussian

open MeasureTheory Set UniformSpace
open scoped TensorProduct InnerProductSpace ComplexOrder Function

/-- A POVM on a Hilbert space is countably additive in matrix coefficients.
Its dependence on the local observation is measurable in those coefficients. -/
structure WeakLocalPOVM (d : ℕ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  effect : Signal d → Set (Signal d) → (H →L[ℂ] H)
  empty : ∀ x, effect x ∅ = 0
  nonmeasurable : ∀ x s, ¬ MeasurableSet s → effect x s = 0
  total : ∀ x, effect x univ = 1
  positive : ∀ x s, MeasurableSet s → (effect x s).IsPositive
  weak_iUnion : ∀ x (s : ℕ → Set (Signal d)), (∀ k, MeasurableSet (s k)) →
    Pairwise (Disjoint on s) → ∀ a b : H,
      HasSum (fun k => ⟪a, effect x (s k) b⟫_ℂ) ⟪a, effect x (⋃ k, s k) b⟫_ℂ
  weak_measurable : ∀ s, MeasurableSet s → ∀ a b : H,
    Measurable (fun x => ⟪a, effect x s b⟫_ℂ)

section Compression

variable {E F H K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Orthogonal compression through an isometric inclusion. -/
noncomputable def compressEffect (e : E →ₗᵢ[ℂ] H) (T : H →L[ℂ] H) : E →L[ℂ] E :=
  e.toContinuousLinearMap.adjoint ∘L T ∘L e.toContinuousLinearMap

theorem compressEffect_inner (e : E →ₗᵢ[ℂ] H) (T : H →L[ℂ] H) (a b : E) :
    ⟪a, compressEffect e T b⟫_ℂ = ⟪e a, T (e b)⟫_ℂ := by
  simp only [compressEffect, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]

theorem compressEffect_positive (e : E →ₗᵢ[ℂ] H) {T : H →L[ℂ] H} (hT : T.IsPositive) :
    (compressEffect e T).IsPositive :=
  hT.adjoint_conj e.toContinuousLinearMap

@[simp] theorem compressEffect_one (e : E →ₗᵢ[ℂ] H) :
    compressEffect e (1 : H →L[ℂ] H) = 1 := by
  simp [compressEffect, ContinuousLinearMap.one_def]

/-- The compressed operators in an orthonormal basis are a genuine
finite-dimensional POVM, including infinitely many Borel results. -/
noncomputable def WeakLocalPOVM.compressMatrix {d n : ℕ} (P : WeakLocalPOVM d H)
    (e : E →ₗᵢ[ℂ] H) (b : OrthonormalBasis (Fin n) ℂ E) : LocalOperatorMeasure d n where
  outcome x :=
    { measureOf' := fun s i j => ⟪e (b i), P.effect x s (e (b j))⟫_ℂ
      empty' := by ext i j; simp [P.empty]
      not_measurable' := by intro s hs; ext i j; simp [P.nonmeasurable x s hs]
      m_iUnion' := by
        intro s hs hd
        change HasSum (fun k (i j : Fin n) => ⟪e (b i), P.effect x (s k) (e (b j))⟫_ℂ)
          (fun (i j : Fin n) => ⟪e (b i), P.effect x (⋃ k, s k) (e (b j))⟫_ℂ)
        exact Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j =>
          P.weak_iUnion x s hs hd (e (b i)) (e (b j)) }
  positive x s hs := by
    let T := compressEffect e (P.effect x s)
    have hmat : (fun i j => ⟪e (b i), P.effect x s (e (b j))⟫_ℂ) =
        T.toLinearMap.toMatrix b.toBasis b.toBasis := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
      change _ = b.repr (T (b j)) i
      rw [OrthonormalBasis.repr_apply_apply]
      exact (compressEffect_inner e _ _ _).symm
    change Matrix.PosSemidef (fun i j => ⟪e (b i), P.effect x s (e (b j))⟫_ℂ)
    rw [hmat]
    exact (LinearMap.posSemidef_toMatrix_iff b).2
      (compressEffect_positive e (P.positive x s hs)).toLinearMap
  measurable_eval s hs := by
    apply Measurable.of_eval_matrix
    intro i j
    exact P.weak_measurable s hs (e (b i)) (e (b j))

@[simp] theorem WeakLocalPOVM.compressMatrix_apply {d n : ℕ} (P : WeakLocalPOVM d H)
    (e : E →ₗᵢ[ℂ] H) (b : OrthonormalBasis (Fin n) ℂ E)
    (x : Signal d) (s : Set (Signal d)) (i j : Fin n) :
    (P.compressMatrix e b).outcome x s i j = ⟪e (b i), P.effect x s (e (b j))⟫_ℂ := rfl

theorem WeakLocalPOVM.compressMatrix_total {d n : ℕ} (P : WeakLocalPOVM d H)
    (e : E →ₗᵢ[ℂ] H) (b : OrthonormalBasis (Fin n) ℂ E) (x : Signal d) :
    (P.compressMatrix e b).outcome x univ = 1 := by
  ext i j
  rw [P.compressMatrix_apply, P.total, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, e.inner_map_map]
  simp [OrthonormalBasis.inner_eq_ite, Matrix.one_apply]

theorem WeakLocalPOVM.compressMatrix_eq_toMatrix {d n : ℕ} (P : WeakLocalPOVM d H)
    (e : E →ₗᵢ[ℂ] H) (b : OrthonormalBasis (Fin n) ℂ E)
    (x : Signal d) (s : Set (Signal d)) :
    (P.compressMatrix e b).outcome x s =
      (compressEffect e (P.effect x s)).toLinearMap.toMatrix b.toBasis b.toBasis := by
  ext i j
  rw [P.compressMatrix_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
  change _ = b.repr (compressEffect e (P.effect x s) (b j)) i
  rw [OrthonormalBasis.repr_apply_apply]
  exact (compressEffect_inner e _ _ _).symm

/-- Measuring the compressed local effects preserves the rectangular Born
coefficient on vectors supported in the two finite local spaces. -/
theorem tensor_compressEffect_inner (e : E →ₗᵢ[ℂ] H) (f : F →ₗᵢ[ℂ] K)
    (A : H →L[ℂ] H) (B : K →L[ℂ] K) (v w : E ⊗[ℂ] F) :
    ⟪v, TensorProduct.mapL (compressEffect e A) (compressEffect f B) w⟫_ℂ =
      ⟪TensorProduct.mapL e.toContinuousLinearMap f.toContinuousLinearMap v,
        TensorProduct.mapL A B
          (TensorProduct.mapL e.toContinuousLinearMap f.toContinuousLinearMap w)⟫_ℂ := by
  refine TensorProduct.inductionOn v (fun a b => ?_) (fun x y hx hy => ?_)
  · refine TensorProduct.inductionOn w (fun c d => ?_) (fun x y hx hy => ?_)
    · simp only [TensorProduct.mapL_tmul, TensorProduct.inner_tmul,
        LinearIsometry.coe_toContinuousLinearMap, compressEffect_inner]
    · simp only [map_add, inner_add_right, hx, hy]
  · simp only [map_add, inner_add_left, hx, hy]

end Compression

#print axioms compressEffect_inner
#print axioms WeakLocalPOVM.compressMatrix
#print axioms WeakLocalPOVM.compressMatrix_total
#print axioms tensor_compressEffect_inner

end Journal.Gaussian
