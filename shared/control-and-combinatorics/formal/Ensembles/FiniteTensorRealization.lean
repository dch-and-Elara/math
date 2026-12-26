import Ensembles.MatrixSteering
import Ensembles.NormalFiniteForward

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory Set UniformSpace
open scoped ComplexOrder Matrix Matrix.Norms.Elementwise ENNReal TensorProduct InnerProductSpace

private abbrev CoordinateHilbert (n : ℕ) := EuclideanSpace ℂ (Fin n)

private noncomputable def matrixEffect (n : ℕ) :
    QuantumMatrix n →L[ℂ] (CoordinateHilbert n →L[ℂ] CoordinateHilbert n) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  exact
    ({ toFun := fun A => (Matrix.toLin b b A).toContinuousLinearMap
       map_add' := by intro A B; ext a; simp
       map_smul' := by intro r A; ext a; simp } :
      QuantumMatrix n →ₗ[ℂ] (CoordinateHilbert n →L[ℂ] CoordinateHilbert n)).toContinuousLinearMap

private theorem matrixEffect_toMatrix {n : ℕ} (A : QuantumMatrix n) :
    let b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
    (matrixEffect n A).toLinearMap.toMatrix b b = A :=
  LinearEquiv.apply_symm_apply _ A

private theorem matrixEffect_one (n : ℕ) : matrixEffect n (1 : QuantumMatrix n) = 1 := by
  apply ContinuousLinearMap.coe_injective
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  apply (LinearMap.toMatrix b b).injective
  rw [matrixEffect_toMatrix]
  simp

private noncomputable def LocalOperatorMeasure.toWeakLocalPOVM {d n : ℕ}
    (A : LocalOperatorMeasure d n) (hA : ∀ x, A.outcome x univ = 1) :
    WeakLocalPOVM d (CoordinateHilbert n) where
  effect x s := matrixEffect n (A.outcome x s)
  empty x := by rw [(A.outcome x).empty, map_zero]
  nonmeasurable x s hs := by rw [(A.outcome x).not_measurable hs, map_zero]
  total x := by rw [hA x, matrixEffect_one]
  positive x s hs := by
    apply (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp
    apply (LinearMap.posSemidef_toMatrix_iff (EuclideanSpace.basisFun (Fin n) ℂ)).mp
    rw [matrixEffect_toMatrix]
    exact A.positive x s hs
  weak_iUnion x s hs hd a b := by
    let L : QuantumMatrix n →L[ℂ] ℂ :=
      (innerSL ℂ a).comp ((ContinuousLinearMap.apply ℂ (CoordinateHilbert n) b).comp (matrixEffect n))
    exact L.hasSum ((A.outcome x).m_iUnion hs hd)
  weak_measurable s hs a b := by
    let L : QuantumMatrix n →L[ℂ] ℂ :=
      (innerSL ℂ a).comp ((ContinuousLinearMap.apply ℂ (CoordinateHilbert n) b).comp (matrixEffect n))
    exact L.continuous.measurable.comp (A.measurable_eval s hs)

private theorem LocalOperatorMeasure.compl_positive {d n : ℕ} (A : LocalOperatorMeasure d n)
    (x : Signal d) {s : Set (Signal d)} (hs : MeasurableSet s) :
    (A.outcome x univ - A.outcome x s).PosSemidef := by
  have h := (A.outcome x).of_union (disjoint_compl_right (a := s)) hs hs.compl
  rw [Set.union_compl_self] at h
  rw [h, add_sub_cancel_left]
  exact A.positive x sᶜ hs.compl

private noncomputable def pulledOperatorMeasure {d n : ℕ}
    (p : FiniteQuantumMeasurements d n) (D : DensitySteering p.rho) :
    LocalOperatorMeasure d n where
  outcome x := (p.alice.outcome x).mapRangeL D.pullback + VectorMeasure.dirac 0 D.remainder
  positive x s hs := by
    change (D.pullback (p.alice.outcome x s) + VectorMeasure.dirac 0 D.remainder s).PosSemidef
    apply (D.pullback_positive _ (p.alice.positive x s hs)).add
    by_cases h : (0 : Signal d) ∈ s
    · rw [VectorMeasure.dirac_apply_of_mem hs h]
      exact D.remainder_positive
    · rw [VectorMeasure.dirac_apply_of_notMem h]
      exact Matrix.PosSemidef.zero
  measurable_eval s hs := by
    change Measurable (fun x => D.pullback (p.alice.outcome x s) + VectorMeasure.dirac 0 D.remainder s)
    have h := D.pullback.continuous.measurable.comp (p.alice.measurable_eval s hs)
    apply Measurable.of_eval_matrix
    intro i j
    exact (h.eval_matrix (i := i) (j := j)).add measurable_const

private theorem pulledOperatorMeasure_total {d n : ℕ}
    (p : FiniteQuantumMeasurements d n) (D : DensitySteering p.rho) (x : Signal d) :
    (pulledOperatorMeasure p D).outcome x univ = 1 := by
  change D.pullback (p.alice.outcome x univ) + VectorMeasure.dirac 0 D.remainder univ = _
  rw [VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _), p.alice_total, D.normalized]

private theorem pulledOperatorMeasure_steer {d n : ℕ}
    (p : FiniteQuantumMeasurements d n) (D : DensitySteering p.rho)
    (x : Signal d) {s : Set (Signal d)} (hs : MeasurableSet s) :
    amplitudeSteer D.amplitude ((pulledOperatorMeasure p D).outcome x s) = p.alice.outcome x s := by
  change amplitudeSteer D.amplitude
    (D.pullback (p.alice.outcome x s) + VectorMeasure.dirac 0 D.remainder s) = _
  rw [map_add, D.steer_pullback _ (p.alice.positive x s hs)
    (p.alice_total x ▸ p.alice.compl_positive x hs)]
  by_cases h : (0 : Signal d) ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem hs h, D.steer_remainder, add_zero]
  · rw [VectorMeasure.dirac_apply_of_notMem h, map_zero, add_zero]

private noncomputable def pureNormalEnsemble {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (v : TensorHilbert H K) (hv : ‖v‖ = 1) : NormalTensorEnsemble H K where
  weight i := if i = 0 then 1 else 0
  weight_nonneg i := by split_ifs <;> norm_num
  weight_sum := by
    have h := hasSum_single (f := fun i : ℕ => if i = 0 then (1 : ℝ) else 0) 0
      (fun i hi => ite_eq_right hi)
    simpa using h
  ket _ := v
  ket_norm _ := hv

private theorem pureNormalEnsemble_expectation {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (v : TensorHilbert H K) (hv : ‖v‖ = 1) (T : TensorHilbert H K →L[ℂ] TensorHilbert H K) :
    ensembleExpectation (pureNormalEnsemble v hv).weight (pureNormalEnsemble v hv).ket T =
      ⟪v, T v⟫_ℂ := by
  unfold ensembleExpectation
  rw [tsum_eq_single 0]
  · simp [pureNormalEnsemble]
  · intro i hi
    simp [pureNormalEnsemble, hi]

set_option maxRecDepth 1600 in
set_option maxHeartbeats 950000 in
/-- Realization of every finite assemblage, including a singular density,
as an actual tensor-product strategy with the same physical kernel. -/
noncomputable def FiniteQuantumPolicy.toNormalTensorPolicy {d n : ℕ}
    (p : FiniteQuantumPolicy d n) : NormalTensorPolicy d := by
  let D := densitySteering p.rho_positive
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let z : EuclideanSpace ℂ (Fin n × Fin n) := WithLp.toLp 2 (fun ij => D.amplitude ij.2 ij.1)
  let ψ := (b.tensorProduct b).repr.symm z
  have hD (j i : Fin n) : tensorAmplitude b b ψ j i = D.amplitude j i := by
    change ((b.tensorProduct b).repr ((b.tensorProduct b).repr.symm z)) (i, j) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hD' : tensorAmplitude b b ψ = D.amplitude := funext (fun j => funext (hD j))
  have hnorm : ‖ψ‖ = 1 := by
    have hh := amplitude_reduced_trace D.amplitude
    rw [D.reduced, p.rho_trace] at hh
    have hn := congrArg Complex.re hh
    simp only [Complex.one_re, Complex.ofReal_re] at hn
    have hnorm2 : ‖z‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      exact Finset.sum_comm.trans hn.symm
    rw [LinearIsometryEquiv.norm_map]
    nlinarith [norm_nonneg z]
  let v : TensorHilbert (CoordinateHilbert n) (CoordinateHilbert n) := ψ
  have hv : ‖v‖ = 1 := (Completion.norm_coe ψ).trans hnorm
  let A := pulledOperatorMeasure p.toFiniteQuantumMeasurements D
  let P := A.toWeakLocalPOVM (pulledOperatorMeasure_total p.toFiniteQuantumMeasurements D)
  let Q := p.bob.toWeakLocalPOVM p.bob_total
  refine
    { leftSpace := ⟨CoordinateHilbert n⟩
      rightSpace := ⟨CoordinateHilbert n⟩
      state := pureNormalEnsemble v hv
      alice := P
      bob := Q
      toNonSignaling := p.toNonSignaling
      born_rectangle := ?_ }
  intro x y s t hs ht
  change p.joint (x, y) (s ×ˢ t) = ENNReal.ofReal (ensembleExpectation
    (pureNormalEnsemble v hv).weight (pureNormalEnsemble v hv).ket
    (completedEffect (P.effect x s) (Q.effect y t))).re
  rw [pureNormalEnsemble_expectation, p.born_rectangle x y s t hs ht]
  have he : ⟪v, completedEffect (P.effect x s) (Q.effect y t) v⟫_ℂ =
      (p.alice.outcome x s * p.bob.outcome y t).trace := by
    change ⟪(ψ : TensorHilbert (CoordinateHilbert n) (CoordinateHilbert n)),
      completedEffect (P.effect x s) (Q.effect y t) ψ⟫_ℂ = _
    rw [completedEffect, ContinuousLinearMap.completion_apply_coe, Completion.inner_coe,
      tensorExpectation_eq_reduced_trace, hD']
    change (D.amplitude * ((matrixEffect n (A.outcome x s)).toLinearMap.toMatrix b.toBasis b.toBasis)ᵀ *
      D.amplitudeᴴ * (matrixEffect n (p.bob.outcome y t)).toLinearMap.toMatrix
        b.toBasis b.toBasis).trace = _
    rw [matrixEffect_toMatrix, matrixEffect_toMatrix]
    change (amplitudeSteer D.amplitude (A.outcome x s) * p.bob.outcome y t).trace = _
    rw [pulledOperatorMeasure_steer p.toFiniteQuantumMeasurements D x hs]
  rw [he]

@[simp] theorem FiniteQuantumPolicy.toNormalTensorPolicy_toNonSignaling {d n : ℕ}
    (p : FiniteQuantumPolicy d n) :
    p.toNormalTensorPolicy.toNonSignaling = p.toNonSignaling := rfl

theorem FiniteQuantumPolicy.toNormalTensorPolicy_pureExpectation {d n : ℕ}
    (p : FiniteQuantumPolicy d n)
    (T : TensorHilbert p.toNormalTensorPolicy.leftSpace.carrier p.toNormalTensorPolicy.rightSpace.carrier
      →L[ℂ] TensorHilbert p.toNormalTensorPolicy.leftSpace.carrier p.toNormalTensorPolicy.rightSpace.carrier) :
    let s := p.toNormalTensorPolicy.state
    ensembleExpectation s.weight s.ket T = ⟪s.ket 0, T (s.ket 0)⟫_ℂ := by
  exact pureNormalEnsemble_expectation _ _ T

theorem normalTensorValue_le_quantumValue (d : ℕ) (σ t : ℝ) :
    normalTensorValue d σ t ≤ quantumValue d σ t := by
  apply le_iInf
  intro n
  apply le_iInf
  intro p
  exact iInf_le
    (fun q : {q : NormalTensorPolicy d // FiniteActionMoments σ q.toNonSignaling} =>
      policyCost σ t q.1.toNonSignaling) ⟨p.1.toNormalTensorPolicy, p.2⟩

/-- Equality of the actual Gaussian cost infima for the normal ensemble
tensor resource and the unrestricted finite matrix resource. -/
theorem normalTensorValue_eq_quantumValue (d : ℕ) (σ t : ℝ) (ht : 0 ≤ t) :
    normalTensorValue d σ t = quantumValue d σ t :=
  le_antisymm (normalTensorValue_le_quantumValue d σ t) (quantumValue_le_normalTensorValue d σ t ht)

theorem normalFiniteInfimumTarget : NormalFiniteInfimumTarget :=
  fun d σ t ht => normalTensorValue_eq_quantumValue d σ t ht.le

#print axioms FiniteQuantumPolicy.toNormalTensorPolicy
#print axioms normalTensorValue_le_quantumValue
#print axioms normalTensorValue_eq_quantumValue
#print axioms normalFiniteInfimumTarget

end Journal.Gaussian
