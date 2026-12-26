
import Gaussian.FiniteQuantumModel
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.VectorMeasure.Prod
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDense

namespace Journal.Gaussian

open MeasureTheory MeasureTheory.VectorMeasure Set Filter
open scoped ENNReal NNReal ComplexOrder MatrixOrder Matrix Matrix.Norms.Elementwise Topology

abbrev QuantumCoordinates (n : ℕ) := Fin n → Fin n → ℂ

private noncomputable def matrixBornPairing (n : ℕ) :
    QuantumMatrix n →L[ℝ] QuantumMatrix n →L[ℝ] ℝ := by
  let inner : QuantumMatrix n → QuantumMatrix n →L[ℝ] ℝ := fun A =>
    ({ toFun := fun B => (A * B).trace.re
       map_add' := by intro B C; simp [Matrix.mul_add]
       map_smul' := by intro r B; simp } :
      QuantumMatrix n →ₗ[ℝ] ℝ).toContinuousLinearMap
  exact ({ toFun := inner
           map_add' := by intro A B; ext C; simp [inner, Matrix.add_mul]
           map_smul' := by intro r A; ext B; simp [inner] } :
    QuantumMatrix n →ₗ[ℝ] QuantumMatrix n →L[ℝ] ℝ).toContinuousLinearMap

/-- The real trace pairing is a continuous real bilinear map on complex matrices. -/
noncomputable def bornPairing (n : ℕ) :
    QuantumCoordinates n →L[ℝ] QuantumCoordinates n →L[ℝ] ℝ :=
  matrixBornPairing n

@[simp] theorem bornPairing_apply {n : ℕ} (A B : QuantumMatrix n) :
    bornPairing n A B = (A * B).trace.re := rfl

open scoped Matrix.Norms.L2Operator in
set_option maxHeartbeats 1000000 in
/-- The trace of the product of two positive matrices is real and nonnegative. -/
theorem bornTrace_nonneg {n : ℕ} {A B : QuantumMatrix n}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  let C := CFC.sqrt A
  have hCs : Cᴴ = C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hsq : C * C = A := CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)
  calc
    0 ≤ (Cᴴ * B * C).trace := (hB.conjTranspose_mul_mul_same C).trace_nonneg
    _ = (A * B).trace := by rw [hCs, Matrix.trace_mul_cycle, hsq]

theorem bornPairing_nonneg {n : ℕ} {A B : QuantumMatrix n}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ bornPairing n A B :=
  (RCLike.nonneg_iff.mp (bornTrace_nonneg hA hB)).1

private noncomputable def matrixEntry (n : ℕ) (i j : Fin n) : QuantumCoordinates n →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℂ) i)

/-- In a fixed finite matrix dimension all operator measures have finite
variation, by domination by the sum of finite real coordinate variations. -/
theorem matrixVectorMeasure_finiteVariation {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : VectorMeasure α (QuantumCoordinates n)) : IsFiniteMeasure (VectorMeasure.variation (V := QuantumCoordinates n) μ) := by
  let R (i j : Fin n) : SignedMeasure α :=
    μ.mapRangeL (Complex.reCLM.comp (matrixEntry n i j))
  let I (i j : Fin n) : SignedMeasure α :=
    μ.mapRangeL (Complex.imCLM.comp (matrixEntry n i j))
  let D : Measure α := ∑ i, ∑ j, ((R i j).totalVariation + (I i j).totalVariation)
  have hfin : IsFiniteMeasure D := ⟨by
    simp [D, ENNReal.sum_lt_top]⟩
  apply isFiniteMeasure_of_le D
  apply VectorMeasure.variation_le_of_forall_eNorm_le
  intro s hs
  have hn : D s ≠ ⊤ := measure_ne_top _ _
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hn]
  apply ENNReal.ofReal_le_ofReal
  refine (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr (fun i => ?_)
  refine (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr (fun j => ?_)
  have hre := (R i j).norm_le_totalVariation s
  have him := (I i j).norm_le_totalVariation s
  have hsum : ((R i j).totalVariation + (I i j).totalVariation) s ≤ D s := by
    simp only [D, sum_apply]
    exact (Finset.single_le_sum (f := fun k =>
      ((R i k).totalVariation + (I i k).totalVariation) s)
      (fun _ _ => by positivity) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun l => ∑ k,
          ((R l k).totalVariation + (I l k).totalVariation) s)
          (fun _ _ => by positivity) (Finset.mem_univ i))
  calc
    _ ≤ |((μ s) i j).re| + |((μ s) i j).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (R i j).totalVariation.real s + (I i j).totalVariation.real s := by
      simpa [R, I, matrixEntry, VectorMeasure.mapRangeL, Real.norm_eq_abs] using add_le_add hre him
    _ = (((R i j).totalVariation + (I i j).totalVariation) s).toReal := by
      rw [add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rfl
    _ ≤ (D s).toReal := ENNReal.toReal_mono hn hsum

private theorem born_integral_nonneg {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : VectorMeasure α (QuantumCoordinates n)) (hμ : ∀ s, MeasurableSet s → Matrix.PosSemidef (μ s))
    {f : α → QuantumCoordinates n} (hf : Measurable f) (hpos : ∀ x, Matrix.PosSemidef (f x))
    (C : ℝ≥0) (hbound : ∀ x, ‖f x‖ ≤ C) :
    0 ≤ VectorMeasure.integral μ f (bornPairing n).flip := by
  classical
  let _ : IsFiniteMeasure (VectorMeasure.variation (V := QuantumCoordinates n) μ) := matrixVectorMeasure_finiteVariation μ
  let S : Set (QuantumCoordinates n) := {A | Matrix.PosSemidef A ∧ ‖A‖ ≤ C}
  have h0 : (0 : QuantumCoordinates n) ∈ S :=
    ⟨Matrix.PosSemidef.zero, by simp⟩
  let F (k : ℕ) := SimpleFunc.approxOn f hf S 0 h0 k
  have hF (k : ℕ) (x : α) : F k x ∈ S := SimpleFunc.approxOn_mem hf h0 k x
  have hsimple (k : ℕ) :
      0 ≤ VectorMeasure.integral μ (F k) (bornPairing n).flip := by
    let fiber (A : QuantumCoordinates n) : Set α := (F k) ⁻¹' {A}
    have hmeas (A : QuantumCoordinates n) : MeasurableSet (fiber A) :=
      (F k).measurable (measurableSet_singleton _)
    have hdecomp (x : α) :
        F k x = ∑ A ∈ (F k).range, (fiber A).indicator (fun _ : α => A) x := by
      rw [Finset.sum_eq_single (F k x)]
      · simp [fiber]
      · intro A _ hA
        simp [fiber, Ne.symm hA]
      · exact fun h => (h (SimpleFunc.mem_range_self (F k) x)).elim
    have hfun : (⇑(F k)) = fun x => ∑ A ∈ (F k).range, (fiber A).indicator (fun _ : α => A) x :=
      funext hdecomp
    rw [hfun]
    rw [VectorMeasure.integral_finsetSum]
    · apply Finset.sum_nonneg
      intro A hA
      rw [VectorMeasure.integral_indicator_const A (hmeas A)]
      obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp hA
      change 0 ≤ bornPairing n (μ (fiber A)) A
      exact bornPairing_nonneg (hμ _ (hmeas A)) (hx ▸ (hF k x).1)
    · intro A _
      exact (integrable_const A).indicator (hmeas A)
  have hlim : Tendsto (fun k => ∫ᵛ x, F k x ∂[(bornPairing n).flip; μ])
      atTop (𝓝 (∫ᵛ x, f x ∂[(bornPairing n).flip; μ])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ))
      (fun k => (F k).measurable.aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ (fun x => (hF k x).2))
      (ae_of_all _ fun x => SimpleFunc.tendsto_approxOn hf h0
        (subset_closure (show f x ∈ S from ⟨hpos x, hbound x⟩)))
  exact ge_of_tendsto hlim (Eventually.of_forall hsimple)

/-- The signed product defined by the Born pairing is nonnegative on every
measurable set, by integrating the positive operator of each fiber. -/
theorem bornProduct_nonneg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {n : ℕ}
    (μ : VectorMeasure α (QuantumCoordinates n)) (ν : VectorMeasure β (QuantumCoordinates n))
    (hμ : ∀ s, MeasurableSet s → Matrix.PosSemidef (μ s))
    (hν : ∀ t, MeasurableSet t → Matrix.PosSemidef (ν t))
    {s : Set (α × β)} (hs : MeasurableSet s) :
    0 ≤ μ.prod ν (bornPairing n) s := by
  let _ : IsFiniteMeasure (VectorMeasure.variation (V := QuantumCoordinates n) μ) := matrixVectorMeasure_finiteVariation μ
  rw [VectorMeasure.prod_apply_eq_integral hs]
  exact born_integral_nonneg μ hμ
    (VectorMeasure.stronglyMeasurable_vectorMeasure_prodMk_left (ν := ν) hs).measurable
    (fun x => hν _ (measurable_prodMk_left hs)) ν.bound
    (fun _ => VectorMeasure.norm_apply_le_bound)

#print axioms bornTrace_nonneg
#print axioms matrixVectorMeasure_finiteVariation
#print axioms bornProduct_nonneg

end Journal.Gaussian
