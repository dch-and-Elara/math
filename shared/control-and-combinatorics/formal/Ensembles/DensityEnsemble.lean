import Ensembles.FiniteTensorRealization
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace Journal.Gaussian

open MeasureTheory Set UniformSpace InnerProductSpace
open scoped InnerProductSpace TensorProduct ComplexOrder ENNReal

/-- A positive operator of trace one on a complex Hilbert space. The trace
uses the unconditional sum of diagonal entries in a Hilbert basis, whose
index type may be uncountable. -/
structure NormalDensity (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] where
  operator : L →L[ℂ] L
  positive : operator.IsPositive
  basisIndex : Type
  basis : HilbertBasis basisIndex ℂ L
  trace_one : HasSum (fun i => (⟪basis i, operator (basis i)⟫_ℂ).re) 1

/-- Diagonal formula for the expectation of a bounded operator in a positive
trace-one density, in the cyclic form Tr(√ρ T √ρ). -/
noncomputable def NormalDensity.expectation {L : Type} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] (ρ : NormalDensity L) (T : L →L[ℂ] L) : ℂ :=
  let R := CFC.sqrt ρ.operator
  ∑' i, ⟪R (ρ.basis i), T (R (ρ.basis i))⟫_ℂ

private theorem sqrt_norm_sq {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] {A : L →L[ℂ] L}
    (hA : A.IsPositive) (x : L) :
    ‖CFC.sqrt A x‖ ^ 2 = (⟪x, A x⟫_ℂ).re := by
  let R := CFC.sqrt A
  have hR := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).adjoint_eq
  have hsq := CFC.sqrt_mul_sqrt_self A hA.nonneg
  calc
    _ = (⟪R x, R x⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) (R x)).symm
    _ = (⟪x, A x⟫_ℂ).re := by
      rw [← ContinuousLinearMap.adjoint_inner_right, show R.adjoint = R from hR, ← hsq]
      rfl

private theorem weight_times_unitExpectation {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] (T : L →L[ℂ] L) {x : L} (hx : x ≠ 0) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) *
        ⟪((‖x‖⁻¹ : ℝ) : ℂ) • x, T (((‖x‖⁻¹ : ℝ) : ℂ) • x)⟫_ℂ = ⟪x, T x⟫_ℂ := by
  have hn : (‖x‖ : ℂ) ≠ 0 := by simp [hx]
  rw [map_smul, inner_smul_left, inner_smul_right]
  change ((‖x‖ ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (((‖x‖⁻¹ : ℝ) : ℂ)) *
    (((‖x‖⁻¹ : ℝ) : ℂ) * ⟪x, T x⟫_ℂ)) = _
  rw [Complex.conj_ofReal, Complex.ofReal_pow, Complex.ofReal_inv]
  field_simp

private theorem unit_normalized {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {x : L} (hx : x ≠ 0) : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

/-- Every positive trace-one density gives a normalized countable ensemble
with the same expectation on every bounded operator. -/
theorem NormalDensity.exists_ensemble {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (ρ : NormalDensity (TensorHilbert H K)) :
    ∃ s : NormalTensorEnsemble H K, ∀ T,
      ensembleExpectation s.weight s.ket T = ρ.expectation T := by
  classical
  let L := TensorHilbert H K
  let x (i : ρ.basisIndex) := CFC.sqrt ρ.operator (ρ.basis i)
  let w (i : ρ.basisIndex) := ‖x i‖ ^ 2
  have hw : HasSum w 1 := by simpa only [w, x, sqrt_norm_sq ρ.positive] using ρ.trace_one
  let I := Function.support w
  let : Countable I := hw.summable.countable_support.to_subtype
  let : Encodable I := Encodable.ofCountable I
  let encode : I → ℕ := Encodable.encode
  have hencode : Function.Injective encode := Encodable.encode_injective
  have hx (i : I) : x i.1 ≠ 0 := by
    intro h
    exact i.2 (by simp [w, h])
  have hI : Nonempty I := by
    by_contra! hn
    have hzero : w = 0 := funext fun i => by
      by_contra hi
      exact hn.false ⟨i, hi⟩
    have h := hw.tsum_eq
    rw [hzero] at h
    simp at h
  let u (i : I) : L := ((‖x i.1‖⁻¹ : ℝ) : ℂ) • x i.1
  have hu (i : I) : ‖u i‖ = 1 := unit_normalized (hx i)
  let wN : ℕ → ℝ := Function.extend encode (w ∘ Subtype.val) 0
  let uN : ℕ → L := Function.extend encode u (fun _ => u (Classical.choice hI))
  have hwn (i : ℕ) : 0 ≤ wN i := by
    by_cases hi : i ∈ range encode
    · obtain ⟨j, rfl⟩ := hi
      rw [show wN = Function.extend encode (w ∘ Subtype.val) 0 from rfl,
        hencode.extend_apply]
      exact sq_nonneg _
    · rw [show wN = Function.extend encode (w ∘ Subtype.val) 0 from rfl,
        Function.extend_apply' _ _ _ hi]
      exact le_rfl
  have hun (i : ℕ) : ‖uN i‖ = 1 := by
    by_cases hi : i ∈ range encode
    · obtain ⟨j, rfl⟩ := hi
      rw [show uN = Function.extend encode u _ from rfl, hencode.extend_apply]
      exact hu j
    · rw [show uN = Function.extend encode u _ from rfl, Function.extend_apply' _ _ _ hi]
      exact hu _
  have hwN : HasSum wN 1 := (hasSum_extend_zero hencode).2
    ((hasSum_subtype_iff_of_support_subset (Subset.rfl : Function.support w ⊆ I)).2 hw)
  let s : NormalTensorEnsemble H K := ⟨wN, hwn, hwN, uN, hun⟩
  refine ⟨s, fun T => ?_⟩
  let F (i : ρ.basisIndex) := ⟪x i, T (x i)⟫_ℂ
  have hFI : Function.support F ⊆ I := by
    intro i hi
    by_contra h
    have hw0 : w i = 0 := Function.notMem_support.mp h
    have hx0 : x i = 0 := by simpa [w, pow_eq_zero_iff] using hw0
    exact hi (by simp [F, hx0])
  let FN (i : ℕ) := (wN i : ℂ) * ⟪uN i, T (uN i)⟫_ℂ
  have hFN : FN = Function.extend encode (F ∘ Subtype.val) 0 := by
    funext i
    by_cases hi : i ∈ range encode
    · obtain ⟨j, rfl⟩ := hi
      simp only [FN, wN, uN, hencode.extend_apply, Function.comp_apply]
      exact weight_times_unitExpectation T (hx j)
    · simp only [FN, wN, Function.extend_apply' _ _ _ hi, Pi.zero_apply, Complex.ofReal_zero,
        zero_mul]
  change ∑' i, FN i = ∑' i, F i
  rw [hFN]
  have hsum := summable_ensembleExpectation hwN.summable hwn hun T
  change Summable FN at hsum
  rw [hFN] at hsum
  have hsI := (hasSum_extend_zero hencode).1 hsum.hasSum
  exact ((hasSum_subtype_iff_of_support_subset hFI).1 hsI).tsum_eq.symm

#print axioms NormalDensity.exists_ensemble

end Journal.Gaussian
