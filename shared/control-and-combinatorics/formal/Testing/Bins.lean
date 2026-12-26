import Testing.Measurements
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn

namespace Journal.Testing

open Matrix Journal.Gaussian Journal.Shorting Journal.KernelBound MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {d n : ℕ}

abbrev StateCoordinates (n : ℕ) := Fin n → Fin n → ℂ

private def coordinates (A : QuantumMatrix n) : StateCoordinates n := fun i j => A i j

private noncomputable def quadraticCLM (v : Fin n → ℂ) : StateCoordinates n →L[ℝ] ℂ :=
  ({ toFun := fun A => star v ⬝ᵥ (A *ᵥ v)
     map_add' := fun A B => by
       exact (congrArg (fun z => star v ⬝ᵥ z) (Matrix.add_mulVec (Matrix.of A) (Matrix.of B) v)).trans
         (dotProduct_add _ _ _)
     map_smul' := fun r A => by
       exact (congrArg (fun z => star v ⬝ᵥ z) (Matrix.smul_mulVec r (Matrix.of A) v)).trans
         (dotProduct_smul _ _ _) } :
    StateCoordinates n →ₗ[ℝ] ℂ).toContinuousLinearMap

theorem integral_posSemidef {A : α → StateCoordinates n} (hA : Integrable A μ)
    (hpos : ∀ᵐ x ∂μ, Matrix.PosSemidef (A x)) : Matrix.PosSemidef (∫ x, A x ∂μ) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  intro v
  let Q := quadraticCLM v
  change 0 ≤ Q (∫ x, A x ∂μ)
  rw [← Q.integral_comp_comm hA]
  have hQ := Q.integrable_comp hA
  refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
  · change 0 ≤ RCLike.re (∫ x, Q (A x) ∂μ)
    rw [← integral_re hQ]
    exact integral_nonneg_of_ae (hpos.mono fun x hx => hx.re_dotProduct_nonneg v)
  · change 0 = RCLike.im (∫ x, Q (A x) ∂μ)
    rw [← integral_im hQ]
    have heq : (fun x => RCLike.im (Q (A x))) =ᵐ[μ] fun _ => 0 :=
      hpos.mono fun x hx => hx.isHermitian.im_star_dotProduct_mulVec_self v
    rw [integral_congr_ae heq, integral_zero]

/-- A cell assemblage from the actual sender measure is integrable against
any finite source law. Domination by the common density gives the bound. -/
theorem alice_cell_integrable (p : FiniteQuantumMeasurements d n) (μ : Measure (Signal d))
    [IsFiniteMeasure μ] {S : Set (Signal d)} (hS : MeasurableSet S) :
    Integrable (fun x => coordinates (p.alice.outcome x S)) μ := by
  let C : ℝ := (open scoped Matrix.Norms.L2Operator in ‖p.rho‖)
  have hm : Measurable (fun x => coordinates (p.alice.outcome x S)) :=
    p.alice.measurable_eval S hS
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  filter_upwards [] with x
  exact (Matrix.norm_le_l2_opNorm _).trans
    (open scoped Matrix.Norms.L2Operator in
      CStarAlgebra.norm_le_norm_of_le_of_nonneg (Matrix.le_iff.mpr (alice_outcome_le_rho p x hS))
        (p.alice.positive x S hS).nonneg)

/-- The unnormalized state of an actual source bin and sender cell. -/
noncomputable def binState (p : FiniteQuantumMeasurements d n) (μ : Measure (Signal d))
    (S T : Set (Signal d)) : QuantumMatrix n :=
  ∫ x in T, coordinates (p.alice.outcome x S) ∂μ

/-- The conditional state B of a positive-probability retained bin. -/
noncomputable def conditionalBinState (p : FiniteQuantumMeasurements d n) (μ : Measure (Signal d))
    (S T : Set (Signal d)) : QuantumMatrix n :=
  (μ.real T)⁻¹ • binState p μ S T

theorem binState_posSemidef (p : FiniteQuantumMeasurements d n) (μ : Measure (Signal d))
    [IsFiniteMeasure μ] {S : Set (Signal d)} (T : Set (Signal d)) (hS : MeasurableSet S) :
    (binState p μ S T).PosSemidef :=
  integral_posSemidef (alice_cell_integrable p (μ.restrict T) hS)
    (ae_of_all _ fun x => p.alice.positive x _ hS)

theorem conditionalBinState_posSemidef (p : FiniteQuantumMeasurements d n)
    (μ : Measure (Signal d)) [IsFiniteMeasure μ] {S : Set (Signal d)} (T : Set (Signal d))
    (hS : MeasurableSet S) : (conditionalBinState p μ S T).PosSemidef :=
  (binState_posSemidef p μ T hS).smul (inv_nonneg.mpr ENNReal.toReal_nonneg)

theorem conditionalBinState_le_rho (p : FiniteQuantumMeasurements d n)
    (μ : Measure (Signal d)) [IsFiniteMeasure μ] {S T : Set (Signal d)}
    (hS : MeasurableSet S) (hp : 0 < μ.real T) : conditionalBinState p μ S T ≼ p.rho := by
  let ν := μ.restrict T
  have hi := alice_cell_integrable p ν hS
  have hconst : Integrable (fun _ : Signal d => coordinates p.rho) ν := integrable_const _
  have hdiff := integral_posSemidef (hconst.sub hi) (ae_of_all ν fun x => alice_outcome_le_rho p x hS)
  have he := integral_sub hconst hi
  rw [integral_const] at he
  have hdiff' := (congrArg (fun Z : StateCoordinates n => Matrix.PosSemidef (Matrix.of Z)) he).mp hdiff
  have hmatrix : Matrix.of (ν.real Set.univ • coordinates p.rho -
      ∫ x, coordinates (p.alice.outcome x S) ∂ν) =
        μ.real T • p.rho - binState p μ S T := by
    ext i j
    simp only [ν, Measure.real, Measure.restrict_apply_univ, binState, coordinates, Matrix.of_apply,
      Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply]
    rfl
  have hd : (μ.real T • p.rho - binState p μ S T).PosSemidef := hmatrix ▸ hdiff'
  have hscaled := hd.smul (inv_nonneg.mpr hp.le)
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hp.ne', one_smul] at hscaled
  exact hscaled

theorem prob_smul_conditionalBinState (p : FiniteQuantumMeasurements d n)
    (μ : Measure (Signal d)) {S T : Set (Signal d)} (hp : 0 < μ.real T) :
    μ.real T • conditionalBinState p μ S T = binState p μ S T := by
  rw [conditionalBinState, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

private noncomputable def traceEffectCLM (F : QuantumMatrix n) : StateCoordinates n →L[ℝ] ℝ :=
  ({ toFun := fun A => tracePair A F
     map_add' := fun A B => tracePair_add_left A B F
     map_smul' := fun r A => tracePair_smul_left r A F } :
    StateCoordinates n →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- A test of the bin-averaged state integrates the actual Born weights. -/
theorem binState_tracePair (p : FiniteQuantumMeasurements d n) (μ : Measure (Signal d))
    [IsFiniteMeasure μ] {S : Set (Signal d)} (T : Set (Signal d)) (hS : MeasurableSet S)
    (F : QuantumMatrix n) :
    tracePair (binState p μ S T) F = ∫ x in T, tracePair (p.alice.outcome x S) F ∂μ :=
  ((traceEffectCLM F).integral_comp_comm (alice_cell_integrable p (μ.restrict T) hS)).symm

/-- Integrating the rectangle lower bound over a source bin. The operator
on the left is the actual bin state, with the bin probability included. -/
theorem bin_test_error_le_tracking (p : FiniteQuantumPolicy d n) (μ : Measure (Signal d))
    [IsFiniteMeasure μ] (y : Signal d) {S U : Set (Signal d)} (T : Set (Signal d))
    (hS : MeasurableSet S) (hU : MeasurableSet U) {δ : ℝ}
    (hsep : ∀ u ∈ S, ∀ v ∈ U, δ ≤ ‖u - v‖ ^ 2) :
    ENNReal.ofReal δ * ENNReal.ofReal
        (tracePair (binState p.toFiniteQuantumMeasurements μ S T) (p.bob.outcome y U)) ≤
      ∫⁻ x in T, staticCellTracking p x y S ∂μ := by
  let F := p.bob.outcome y U
  let w := fun x => tracePair (p.alice.outcome x S) F
  let ν := μ.restrict T
  have hw : Integrable w ν :=
    (traceEffectCLM F).integrable_comp (alice_cell_integrable p.toFiniteQuantumMeasurements ν hS)
  have hwpos (x : Signal d) : 0 ≤ w x :=
    tracePair_nonneg (p.alice.positive x S hS) (p.bob.positive y U hU)
  have hwmeas : Measurable w := (traceEffectCLM F).measurable.comp
    (show Measurable (fun x => coordinates (p.alice.outcome x S)) from
      p.alice.measurable_eval S hS)
  rw [binState_tracePair p.toFiniteQuantumMeasurements μ T hS]
  change ENNReal.ofReal δ * ENNReal.ofReal (∫ x, w x ∂ν) ≤
    ∫⁻ x, staticCellTracking p x y S ∂ν
  have hwm : Measurable (fun x => ENNReal.ofReal (w x)) := ENNReal.measurable_ofReal.comp hwmeas
  rw [ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ hwpos), ← lintegral_const_mul _ hwm]
  exact lintegral_mono fun x => born_rectangle_tracking_lower p x y hS hU hsep

#print axioms conditionalBinState_le_rho
#print axioms binState_tracePair
#print axioms bin_test_error_le_tracking

end Journal.Testing
