import Testing.ContinuousMoments
import Testing.Bins
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Journal.Testing

open Matrix Journal.Gaussian Journal.KernelBound
open MeasureTheory MeasureTheory.VectorMeasure Set Filter
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.Elementwise Topology

variable {X : Type*} [MeasurableSpace X] {d n : ℕ}

/-- If the scalar measure on Borel sets is the Born pairing, its bounded
readout integrals are exactly the trace pairing with the operator moment. -/
theorem operatorMoment_tracePair_of_measure (μ : VectorMeasure X (QuantumCoordinates n))
    (ν : Measure X) [IsFiniteMeasure ν] (A : QuantumMatrix n)
    (hν : ∀ S, MeasurableSet S → ν.real S = tracePair A (μ S))
    (f : X → ℝ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |f x| ≤ C) :
    tracePair A (operatorMoment μ f) = ∫ x, f x ∂ν := by
  classical
  let _ : IsFiniteMeasure μ.variation := matrixVectorMeasure_finiteVariation μ
  let S : Set ℝ := {r | |r| ≤ C}
  have h0 : (0 : ℝ) ∈ S := by simpa [S] using hC
  let F (k : ℕ) := SimpleFunc.approxOn f hf S 0 h0 k
  have hF (k : ℕ) (x : X) : ‖F k x‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact SimpleFunc.approxOn_mem hf h0 k x
  have hc (x : X) : Tendsto (fun k => F k x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn hf h0 (subset_closure (show f x ∈ S from hbound x))
  have hlim₁ : Tendsto (fun k => operatorMoment μ (F k)) atTop (𝓝 (operatorMoment μ f)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => (F k).measurable.aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ (hF k)) (ae_of_all _ hc)
  have hlim₂ : Tendsto (fun k => ∫ x, F k x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => (F k).measurable.aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ (hF k)) (ae_of_all _ hc)
  have heq (k : ℕ) : tracePair A (operatorMoment μ (F k)) = ∫ x, F k x ∂ν := by
    let g := F k
    let T (a : g.range) : Set X := g ⁻¹' {a.val}
    have hT (a : g.range) : MeasurableSet (T a) := g.measurable (measurableSet_singleton _)
    have hsum (x : X) : g x = ∑ a : g.range, (T a).indicator (fun _ => a.val) x := by
      let a₀ : g.range := ⟨g x, g.mem_range_self x⟩
      rw [Finset.sum_eq_single a₀]
      · simp [a₀, T]
      · intro a _ h
        have ha : g x ≠ a.val := fun he => h (Subtype.ext he.symm)
        simp [T, ha]
      · simp
    change tracePair A (operatorMoment μ g) = ∫ x, g x ∂ν
    rw [show operatorMoment μ g = ∑ a : g.range, (a.val : ℝ) • Matrix.of (μ (T a)) from
      operatorMoment_simple μ g id]
    simp only [tracePair_sum_right, tracePair_smul_right]
    conv_rhs => rw [show (⇑g) = fun x => ∑ a : g.range, (T a).indicator (fun _ => a.val) x from funext hsum]
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [MeasureTheory.integral_indicator_const a.val (hT a), hν _ (hT a), smul_eq_mul, mul_comm]
      rfl
    · intro a _
      exact (integrable_const _).indicator (hT a)
  have hb := ((bornPairing n A).continuous.tendsto (operatorMoment μ f)).comp hlim₁
  change Tendsto (fun k => tracePair A (operatorMoment μ (F k))) atTop (𝓝 (tracePair A (operatorMoment μ f))) at hb
  simp_rw [heq] at hb
  exact tendsto_nhds_unique hb hlim₂

/-- The unnormalized measured receiver distribution in a chosen sender cell. -/
noncomputable def receiverOnCell (p : FiniteQuantumPolicy d n) (x y : Signal d)
    (S : Set (Signal d)) : Measure (Signal d) :=
  ((p.joint (x, y)).restrict (S ×ˢ univ)).map Prod.snd

theorem receiverOnCell_apply (p : FiniteQuantumPolicy d n) (x y : Signal d)
    {S T : Set (Signal d)} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    receiverOnCell p x y S T =
      ENNReal.ofReal (tracePair (p.alice.outcome x S) (p.bob.outcome y T)) := by
  rw [receiverOnCell, Measure.map_apply measurable_snd hT,
    Measure.restrict_apply (measurable_snd hT),
    show Prod.snd ⁻¹' T ∩ (S ×ˢ univ) = S ×ˢ T by ext z; simp [and_comm],
    p.born_rectangle x y S T hS hT]
  rfl

/-- The operator moment is paid for by the original receiver distribution,
restricted to the actual sender cell. -/
theorem receiver_cell_moment_actual (p : FiniteQuantumPolicy d n) (x y : Signal d)
    {S : Set (Signal d)} (hS : MeasurableSet S) (f : Signal d → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |f x| ≤ C) :
    tracePair (p.alice.outcome x S) (operatorMoment (p.bob.outcome y) f) =
      ∫ v, f v ∂receiverOnCell p x y S := by
  let _ : IsFiniteMeasure (receiverOnCell p x y S) :=
    Measure.isFiniteMeasure_map _ _
  apply operatorMoment_tracePair_of_measure _ _ _ _ _ hf hC hbound
  intro T hT
  rw [Measure.real, receiverOnCell_apply p x y hS hT,
    ENNReal.toReal_ofReal (tracePair_nonneg (p.alice.positive x S hS) (p.bob.positive y T hT))]
  rfl

#print axioms receiver_cell_moment_actual

end Journal.Testing
