import Testing.Moments
import Gaussian.QuantumBornMeasure

namespace Journal.Testing

open Matrix Journal.Gaussian Journal.Shorting Journal.KernelBound
open MeasureTheory MeasureTheory.VectorMeasure Set Filter
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise Topology

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- The actual operator-measure moment of a scalar readout. -/
noncomputable def operatorMoment (μ : VectorMeasure X (QuantumCoordinates n)) (f : X → ℝ) :
    QuantumMatrix n := ∫ᵛ x, f x ∂•μ

theorem operatorMoment_simple (μ : VectorMeasure X (QuantumCoordinates n))
    [IsFiniteMeasure μ.variation] (f : SimpleFunc X ℝ) (g : ℝ → ℝ) :
    operatorMoment μ (fun x => g (f x)) =
      ∑ a : f.range, g a.val • μ (f ⁻¹' {a.val}) := by
  classical
  have heq (x : X) : g (f x) =
      ∑ a : f.range, (f ⁻¹' {a.val}).indicator (fun _ => g a.val) x := by
    let a₀ : f.range := ⟨f x, f.mem_range_self x⟩
    rw [Finset.sum_eq_single a₀]
    · simp [a₀]
    · intro a _ h
      have ha : f x ≠ a.val := fun he => h (Subtype.ext he.symm)
      simp [ha]
    · simp
  have h : (∫ᵛ x, g (f x) ∂•μ : QuantumCoordinates n) =
      ∑ a : f.range, g a.val • μ (f ⁻¹' {a.val}) := by
    rw [funext heq, VectorMeasure.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro a _
      rw [VectorMeasure.integral_indicator_const (g a.val) (f.measurable (measurableSet_singleton _))]
      rfl
    · intro a _
      exact (integrable_const _).indicator (f.measurable (measurableSet_singleton _))
  exact h

private theorem simple_operator_moment_square_le (μ : VectorMeasure X (QuantumCoordinates n))
    [IsFiniteMeasure μ.variation] (hμ : ∀ S, MeasurableSet S → Matrix.PosSemidef (μ S))
    (hnorm : μ univ = (1 : QuantumMatrix n)) (f : SimpleFunc X ℝ) :
    operatorMoment μ f * operatorMoment μ f ≼ operatorMoment μ (fun x => f x ^ 2) := by
  classical
  let E (a : f.range) : QuantumMatrix n := μ (f ⁻¹' {a.val})
  have hE (a : f.range) : (E a).PosSemidef := hμ _ (f.measurable (measurableSet_singleton _))
  have hs : ∑ a, E a = 1 := by
    have hu : (⋃ a : f.range, f ⁻¹' {a.val}) = univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      exact ⟨⟨f x, f.mem_range_self x⟩, rfl⟩
    have hd : Pairwise (fun a b : f.range => Disjoint (f ⁻¹' {a.val}) (f ⁻¹' {b.val})) := by
      intro a b hab
      refine Set.disjoint_left.mpr fun x ha hb => hab (Subtype.ext ?_)
      exact (show f x = a.val from ha).symm.trans (show f x = b.val from hb)
    have ht := μ.of_disjoint_iUnion (fun a : f.range => f.measurable (measurableSet_singleton a.val)) hd
    rw [hu, hnorm, tsum_fintype] at ht
    exact ht.symm
  have hm := first_square_le_secondMoment (fun a : f.range => a.val) E hE hs
  rw [show operatorMoment μ f = directional (fun a : f.range => a.val) E from
      operatorMoment_simple μ f id,
    show operatorMoment μ (fun x => f x ^ 2) = secondMoment (fun a : f.range => a.val) E from
      operatorMoment_simple μ f (fun a => a ^ 2)]
  exact hm

/-- Second-moment domination for the actual Borel operator measure, via bounded
simple readouts and closure of the PSD cone. -/
private theorem operator_moment_facts (μ : VectorMeasure X (QuantumCoordinates n))
    (hμ : ∀ S, MeasurableSet S → Matrix.PosSemidef (μ S)) (hnorm : μ univ = (1 : QuantumMatrix n))
    (f : X → ℝ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |f x| ≤ C) :
    (operatorMoment μ f).IsHermitian ∧
      operatorMoment μ f * operatorMoment μ f ≼ operatorMoment μ (fun x => f x ^ 2) := by
  classical
  let _ : IsFiniteMeasure μ.variation := matrixVectorMeasure_finiteVariation μ
  let S : Set ℝ := {r | |r| ≤ C}
  have h0 : (0 : ℝ) ∈ S := by simpa [S] using hC
  let F (k : ℕ) := SimpleFunc.approxOn f hf S 0 h0 k
  have hF (k : ℕ) (x : X) : |F k x| ≤ C := SimpleFunc.approxOn_mem hf h0 k x
  have hc (x : X) : Tendsto (fun k => F k x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn hf h0 (subset_closure (show f x ∈ S from hbound x))
  have hlim₁ : Tendsto (fun k => operatorMoment μ (F k)) atTop (𝓝 (operatorMoment μ f)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => (F k).measurable.aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hF k x)
      (ae_of_all _ hc)
  have hlim₂ : Tendsto (fun k => operatorMoment μ (fun x => F k x ^ 2))
      atTop (𝓝 (operatorMoment μ (fun x => f x ^ 2))) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C ^ 2)
      (fun k => ((F k).measurable.pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (F k x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hF k x) 2)
      (ae_of_all _ fun x => (hc x).pow 2)
  have hclosed : IsClosed {A : QuantumMatrix n | A.PosSemidef} :=
    isClosed_setOfPred_posSemidef
  have hm (k : ℕ) :
      (operatorMoment μ (fun x => F k x ^ 2) - operatorMoment μ (F k) * operatorMoment μ (F k)).PosSemidef :=
    simple_operator_moment_square_le μ hμ hnorm (F k)
  refine ⟨?_, hclosed.mem_of_tendsto (hlim₂.sub (hlim₁.mul hlim₁)) (Eventually.of_forall hm)⟩
  apply Matrix.isClosed_setOfPred_isHermitian.mem_of_tendsto hlim₁
  apply Eventually.of_forall
  intro k
  have heq : operatorMoment μ (F k) =
      directional (fun a : (F k).range => a.val) (fun a => μ ((F k) ⁻¹' {a.val})) :=
    operatorMoment_simple μ (F k) id
  rw [heq]
  exact directional_hermitian _ _ (fun a =>
    (hμ _ ((F k).measurable (measurableSet_singleton a.val))).isHermitian)

theorem operator_moment_square_le (μ : VectorMeasure X (QuantumCoordinates n))
    (hμ : ∀ S, MeasurableSet S → Matrix.PosSemidef (μ S)) (hnorm : μ univ = (1 : QuantumMatrix n))
    (f : X → ℝ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |f x| ≤ C) :
    operatorMoment μ f * operatorMoment μ f ≼ operatorMoment μ (fun x => f x ^ 2) :=
  (operator_moment_facts μ hμ hnorm f hf hC hbound).2

theorem operatorMoment_sub_const (μ : VectorMeasure X (QuantumCoordinates n))
    (hnorm : μ univ = (1 : QuantumMatrix n)) (f : X → ℝ) (hf : Measurable f)
    {C : ℝ} (hbound : ∀ x, |f x| ≤ C) (H : ℝ) :
    operatorMoment μ (fun x => f x - H) = operatorMoment μ f - H • 1 := by
  let _ : IsFiniteMeasure μ.variation := matrixVectorMeasure_finiteVariation μ
  have hi : μ.Integrable f := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hbound x)
  have h : (∫ᵛ x, f x - H ∂•μ : QuantumCoordinates n) =
      (∫ᵛ x, f x ∂•μ) - H • μ univ := by
    rw [VectorMeasure.integral_fun_sub hi (integrable_const _), VectorMeasure.integral_const]
    rfl
  change _ = (_ : QuantumMatrix n)
  exact h.trans (congrArg (fun X => (∫ᵛ x, f x ∂•μ) - H • X) hnorm)

/-- The continuous version specializes directly to a receiver measurement at
any observation; its total identity and positivity come from the strategy. -/
theorem receiver_moment_square_le {d : ℕ} (p : FiniteQuantumMeasurements d n) (y : Signal d)
    (f : Signal d → ℝ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |f x| ≤ C) :
    operatorMoment (p.bob.outcome y) f * operatorMoment (p.bob.outcome y) f ≼
      operatorMoment (p.bob.outcome y) (fun x => f x ^ 2) :=
  operator_moment_square_le (p.bob.outcome y) (p.bob.positive y) (p.bob_total y) f hf hC hbound

/-- Real readouts of the original Borel receiver observable yield Hermitian
first moments, without requiring a finite outcome alphabet. -/
theorem receiver_moment_hermitian {d : ℕ} (p : FiniteQuantumMeasurements d n) (y : Signal d)
    (f : Signal d → ℝ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |f x| ≤ C) :
    (operatorMoment (p.bob.outcome y) f).IsHermitian :=
  (operator_moment_facts (p.bob.outcome y) (p.bob.positive y) (p.bob_total y) f hf hC hbound).1

#print axioms operator_moment_square_le
#print axioms receiver_moment_square_le
#print axioms receiver_moment_hermitian

end Journal.Testing
