import Ensembles.NormalDensityBridge

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory Set UniformSpace
open scoped InnerProductSpace TensorProduct ENNReal

@[simp] theorem completedEffect_one_one {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    completedEffect (1 : H →L[ℂ] H) (1 : K →L[ℂ] K) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  refine Completion.induction_on v (isClosed_eq (completedEffect _ _).continuous
    (1 : TensorHilbert H K →L[ℂ] TensorHilbert H K).continuous) (fun z => ?_)
  rw [completedEffect, ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_apply]
  change ((TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) (LinearMap.id : K →ₗ[ℂ] K) z :
    H ⊗[ℂ] K) : TensorHilbert H K) = z
  rw [TensorProduct.map_id]
  rfl

@[simp] theorem NormalDensity.expectation_one {H K : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ρ : NormalDensity (TensorHilbert H K)) : ρ.expectation 1 = 1 := by
  obtain ⟨s, hs⟩ := ρ.exists_ensemble
  rw [← hs]
  have h : HasSum (fun i => (s.weight i : ℂ)) 1 := Complex.hasSum_ofReal.2 s.weight_sum
  simpa [ensembleExpectation, inner_self_eq_norm_sq_to_K, s.ket_norm] using h.tsum_eq

/-- Normalization and both locality laws follow from the rectangle Born
rule for a measurable kernel and normalized local POVMs. -/
def NormalDensityPolicy.ofBornKernel {d : ℕ} (H K : LocalHilbertSpace)
    (ρ : NormalDensity (TensorHilbert H.carrier K.carrier))
    (P : WeakLocalPOVM d H.carrier) (Q : WeakLocalPOVM d K.carrier)
    (κ : Kernel (InputPair d) (ActionPair d))
    (hκ : ∀ x y s t, MeasurableSet s → MeasurableSet t →
      κ (x, y) (s ×ˢ t) =
        ENNReal.ofReal (ρ.expectation (completedEffect (P.effect x s) (Q.effect y t))).re) :
    NormalDensityPolicy d where
  leftSpace := H
  rightSpace := K
  state := ρ
  alice := P
  bob := Q
  toNonSignaling :=
    { joint := κ
      probability := by
        refine ⟨fun ⟨x, y⟩ => ⟨?_⟩⟩
        rw [← Set.univ_prod_univ, hκ x y univ univ MeasurableSet.univ MeasurableSet.univ,
          P.total, Q.total, completedEffect_one_one, NormalDensity.expectation_one]
        simp
      sender_local := by
        intro x y y'
        ext s hs
        rw [Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs]
        rw [show Prod.fst ⁻¹' s = s ×ˢ (univ : Set (Signal d)) by ext z; simp]
        rw [hκ x y s univ hs MeasurableSet.univ, hκ x y' s univ hs MeasurableSet.univ, Q.total, Q.total]
      receiver_local := by
        intro x x' y
        ext t ht
        rw [Measure.map_apply measurable_snd ht, Measure.map_apply measurable_snd ht]
        rw [show Prod.snd ⁻¹' t = (univ : Set (Signal d)) ×ˢ t by ext z; simp]
        rw [hκ x y univ t MeasurableSet.univ ht, hκ x' y univ t MeasurableSet.univ ht, P.total, P.total] }
  born_rectangle := hκ

theorem NormalDensityPolicy.joint_unique {d : ℕ} (p : NormalDensityPolicy d)
    (κ : Kernel (InputPair d) (ActionPair d))
    (hκ : ∀ x y s t, MeasurableSet s → MeasurableSet t →
      κ (x, y) (s ×ˢ t) =
        ENNReal.ofReal (p.state.expectation (completedEffect (p.alice.effect x s) (p.bob.effect y t))).re) :
    κ = p.toNonSignaling.joint := by
  ext xy S hS
  obtain ⟨x, y⟩ := xy
  let q := NormalDensityPolicy.ofBornKernel p.leftSpace p.rightSpace p.state p.alice p.bob κ hκ
  let : IsProbabilityMeasure (κ (x, y)) := q.toNonSignaling.probability.isProbabilityMeasure (x, y)
  have h : κ (x, y) = p.toNonSignaling.joint (x, y) := by
    apply Measure.ext_prod
    intro s t hs ht
    rw [hκ x y s t hs ht, p.born_rectangle x y s t hs ht]
  rw [h]

#print axioms NormalDensityPolicy.ofBornKernel
#print axioms NormalDensityPolicy.joint_unique

end Journal.Gaussian
