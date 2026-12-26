import Ensembles.DensityEnsemble

namespace Journal.Gaussian

open MeasureTheory Set UniformSpace InnerProductSpace
open scoped InnerProductSpace TensorProduct ComplexOrder ENNReal

private theorem rankOne_diagonal {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (v z : L) : ⟪z, rankOne ℂ v v z⟫_ℂ = ((‖⟪z, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  have h : ⟪v, z⟫_ℂ = (starRingEnd ℂ) ⟪z, v⟫_ℂ := (inner_conj_symm v z).symm
  rw [rankOne_apply, inner_smul_right, h, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The positive trace-one operator of a unit vector. -/
noncomputable def NormalDensity.pure {L : Type} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] (v : L) (hv : ‖v‖ = 1) : NormalDensity L := by
  classical
  let h := exists_hilbertBasis (𝕜 := ℂ) (E := L)
  let S := Classical.choose h
  let b := Classical.choose (Classical.choose_spec h)
  refine ⟨rankOne ℂ v v, isPositive_rankOne_self v, S, b, ?_⟩
  simpa only [rankOne_diagonal, Complex.ofReal_re, hv, one_pow] using b.hasSum_norm_inner_sq v

theorem NormalDensity.pure_expectation {L : Type} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] (v : L) (hv : ‖v‖ = 1) (T : L →L[ℂ] L) :
    (NormalDensity.pure v hv).expectation T = ⟪v, T v⟫_ℂ := by
  let b := (NormalDensity.pure v hv).basis
  let R := rankOne ℂ v v
  have hre : CFC.sqrt R = R :=
    (CFC.sqrt_eq_iff R R (isPositive_rankOne_self v).nonneg (isPositive_rankOne_self v).nonneg).2
      (isIdempotentElem_rankOne_self hv).eq
  change (∑' i, ⟪CFC.sqrt R (b i), T (CFC.sqrt R (b i))⟫_ℂ) = _
  rw [hre]
  have h : HasSum (fun i => ((‖⟪b i, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) 1 :=
    Complex.hasSum_ofReal.2 (by simpa [hv] using b.hasSum_norm_inner_sq v)
  have hh := (h.mul_right ⟪v, T v⟫_ℂ).tsum_eq
  rw [one_mul] at hh
  rw [← hh]
  apply tsum_congr
  intro i
  dsimp only [R]
  rw [rankOne_apply, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  change (starRingEnd ℂ) ⟪v, b i⟫_ℂ * ⟪v, b i⟫_ℂ * ⟪v, T v⟫_ℂ = _
  have h' : ⟪v, b i⟫_ℂ = (starRingEnd ℂ) ⟪b i, v⟫_ℂ := (inner_conj_symm v (b i)).symm
  rw [inner_conj_symm, h', Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The tensor-product strategy of §1 in positive trace-one density form.
The local measurements are weakly countably additive over all Borel sets. -/
structure NormalDensityPolicy (d : ℕ) where
  leftSpace : LocalHilbertSpace
  rightSpace : LocalHilbertSpace
  state : NormalDensity (TensorHilbert leftSpace.carrier rightSpace.carrier)
  alice : WeakLocalPOVM d leftSpace.carrier
  bob : WeakLocalPOVM d rightSpace.carrier
  toNonSignaling : NonSignalingPolicy d
  born_rectangle : ∀ x y s t, MeasurableSet s → MeasurableSet t →
    toNonSignaling.joint (x, y) (s ×ˢ t) =
      ENNReal.ofReal (state.expectation (completedEffect (alice.effect x s) (bob.effect y t))).re

noncomputable def NormalDensityPolicy.toNormalTensorPolicy {d : ℕ}
    (p : NormalDensityPolicy d) : NormalTensorPolicy d where
  leftSpace := p.leftSpace
  rightSpace := p.rightSpace
  state := p.state.exists_ensemble.choose
  alice := p.alice
  bob := p.bob
  toNonSignaling := p.toNonSignaling
  born_rectangle x y s t hs ht := by
    rw [p.state.exists_ensemble.choose_spec]
    exact p.born_rectangle x y s t hs ht

noncomputable def FiniteQuantumPolicy.toNormalDensityPolicy {d n : ℕ}
    (p : FiniteQuantumPolicy d n) : NormalDensityPolicy d where
  leftSpace := p.toNormalTensorPolicy.leftSpace
  rightSpace := p.toNormalTensorPolicy.rightSpace
  state := NormalDensity.pure (p.toNormalTensorPolicy.state.ket 0)
    (p.toNormalTensorPolicy.state.ket_norm 0)
  alice := p.toNormalTensorPolicy.alice
  bob := p.toNormalTensorPolicy.bob
  toNonSignaling := p.toNonSignaling
  born_rectangle x y s t hs ht := by
    rw [NormalDensity.pure_expectation, ← p.toNormalTensorPolicy_pureExpectation]
    exact p.toNormalTensorPolicy.born_rectangle x y s t hs ht

noncomputable def normalDensityValue (d : ℕ) (σ t : ℝ) : ℝ≥0∞ :=
  ⨅ p : {p : NormalDensityPolicy d // FiniteActionMoments σ p.toNonSignaling},
    policyCost σ t p.1.toNonSignaling

theorem normalDensityValue_le_quantumValue (d : ℕ) (σ t : ℝ) :
    normalDensityValue d σ t ≤ quantumValue d σ t := by
  apply le_iInf
  intro n
  apply le_iInf
  intro p
  exact iInf_le
    (fun q : {q : NormalDensityPolicy d // FiniteActionMoments σ q.toNonSignaling} =>
      policyCost σ t q.1.toNonSignaling) ⟨p.1.toNormalDensityPolicy, p.2⟩

/-- The §1 finite-dimensional reduction for arbitrary tensor-product
positive trace-one normal states and the original Gaussian cost. -/
theorem normalDensityValue_eq_quantumValue (d : ℕ) (σ t : ℝ) (ht : 0 ≤ t) :
    normalDensityValue d σ t = quantumValue d σ t := by
  apply le_antisymm (normalDensityValue_le_quantumValue d σ t)
  apply le_iInf
  intro p
  refine (quantumValue_le_normalTensorValue d σ t ht).trans ?_
  exact iInf_le
    (fun q : {q : NormalTensorPolicy d // FiniteActionMoments σ q.toNonSignaling} =>
      policyCost σ t q.1.toNonSignaling) ⟨p.1.toNormalTensorPolicy, p.2⟩

/-- A cost witness version of the reduction, directly for density strategies. -/
theorem NormalDensityPolicy.exists_finiteQuantumPolicy_cost_lt {d : ℕ}
    (p : NormalDensityPolicy d) {σ t : ℝ} (ht : 0 ≤ t)
    (hp : FiniteActionMoments σ p.toNonSignaling) {L : ℝ≥0∞}
    (hL : policyCost σ t p.toNonSignaling < L) :
    ∃ (m : ℕ) (q : FiniteQuantumPolicy d m),
      FiniteActionMoments σ q.toNonSignaling ∧ policyCost σ t q.toNonSignaling < L :=
  p.toNormalTensorPolicy.exists_finiteQuantumPolicy_cost_lt ht hp hL

theorem normalDensityValue_lt_top (d : ℕ) (σ t : ℝ) : normalDensityValue d σ t < ⊤ :=
  (normalDensityValue_le_quantumValue d σ t).trans_lt (quantumValue_lt_top d σ t)


theorem normalDensity_real_values_nonnegative_ordered (d : ℕ) (σ t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (nonsignalingValue d σ t).toReal ∧
      (nonsignalingValue d σ t).toReal ≤ (normalDensityValue d σ t).toReal ∧
      (normalDensityValue d σ t).toReal ≤ (deterministicValue d σ t).toReal := by
  rw [normalDensityValue_eq_quantumValue d σ t ht]
  exact real_values_nonnegative_ordered d σ t

#print axioms normalDensityValue_lt_top
#print axioms normalDensity_real_values_nonnegative_ordered
#print axioms NormalDensity.pure_expectation
#print axioms FiniteQuantumPolicy.toNormalDensityPolicy
#print axioms normalDensityValue_eq_quantumValue
#print axioms NormalDensityPolicy.exists_finiteQuantumPolicy_cost_lt

end Journal.Gaussian
