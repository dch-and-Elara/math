import Testing.Bins

namespace Journal.Testing

open Journal.Gaussian Journal.Shorting Matrix
open MeasureTheory MeasureTheory.VectorMeasure Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.Elementwise

variable {d n : ℕ}

/-- The sender state induced by a Borel selection on the joint space of the
source and sender signal. The retained output set may depend on the source. -/
def retainedAt (p : FiniteQuantumMeasurements d n) (W : Set (Signal d × Signal d))
    (x : Signal d) : StateCoordinates n :=
  fun i j => p.alice.outcome x (Prod.mk x ⁻¹' W) i j

theorem retainedAt_measurable (p : FiniteQuantumMeasurements d n)
    {W : Set (Signal d × Signal d)} (hW : MeasurableSet W) :
    Measurable (retainedAt p W) := by
  induction W, hW using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty =>
    have heq : retainedAt p ∅ = fun _ => 0 := by
      funext x i j
      simp [retainedAt]
    rw [heq]
    exact measurable_const
  | basic D hD =>
    obtain ⟨S, hS, T, hT, rfl⟩ := hD
    let q (x : Signal d) : StateCoordinates n := fun i j => p.alice.outcome x T i j
    have heq : retainedAt p (S ×ˢ T) = S.indicator q := by
      funext x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        have hs : Prod.mk x ⁻¹' (S ×ˢ T) = T := by ext v; simp [hx]
        funext i j
        simp only [retainedAt, hs, q]
      · rw [indicator_of_notMem hx]
        have hs : Prod.mk x ⁻¹' (S ×ˢ T) = ∅ := by ext v; simp [hx]
        funext i j
        simp [retainedAt, hs]
    rw [heq]
    exact (show Measurable q from p.alice.measurable_eval T hT).indicator hS
  | compl D hD ih =>
    let ρ : StateCoordinates n := fun i j => p.rho i j
    have heq : retainedAt p Dᶜ = fun x => ρ - retainedAt p D x := by
      funext x i j
      simp only [retainedAt, preimage_compl, VectorMeasure.of_compl (measurable_prodMk_left hD),
        p.alice_total]
      rfl
    rw [heq]
    exact measurable_const.sub ih
  | iUnion f hfd hfm ih =>
    have heq : retainedAt p (⋃ i, f i) = fun x => ∑' i, retainedAt p (f i) x := by
      funext x
      have hd : Pairwise fun i j => Disjoint (Prod.mk x ⁻¹' f i) (Prod.mk x ⁻¹' f j) :=
        fun i j hij => (hfd hij).preimage _
      have h :=
        (p.alice.outcome x).of_disjoint_iUnion (fun i => measurable_prodMk_left (hfm i)) hd
      rw [← Set.preimage_iUnion] at h
      exact h
    rw [heq]
    exact Measurable.tsum ih

theorem retainedAt_posSemidef (p : FiniteQuantumMeasurements d n)
    {W : Set (Signal d × Signal d)} (hW : MeasurableSet W) (x : Signal d) :
    Matrix.PosSemidef (retainedAt p W x) :=
  p.alice.positive x _ (measurable_prodMk_left hW)

theorem retainedAt_le_rho (p : FiniteQuantumMeasurements d n)
    {W : Set (Signal d × Signal d)} (hW : MeasurableSet W) (x : Signal d) :
    retainedAt p W x ≼ p.rho :=
  alice_outcome_le_rho p x (measurable_prodMk_left hW)

theorem retainedAt_integrable (p : FiniteQuantumMeasurements d n) (μ : Measure (Signal d))
    [IsFiniteMeasure μ] {W : Set (Signal d × Signal d)} (hW : MeasurableSet W) :
    Integrable (retainedAt p W) μ := by
  let C : ℝ := (open scoped Matrix.Norms.L2Operator in ‖p.rho‖)
  refine Integrable.of_bound (retainedAt_measurable p hW).aestronglyMeasurable C ?_
  exact ae_of_all _ fun x => (Matrix.norm_le_l2_opNorm (retainedAt p W x)).trans
    (open scoped Matrix.Norms.L2Operator in
      CStarAlgebra.norm_le_norm_of_le_of_nonneg (Matrix.le_iff.mpr (retainedAt_le_rho p hW x))
        (retainedAt_posSemidef p hW x).nonneg)

theorem retained_bin_posSemidef (p : FiniteQuantumMeasurements d n) (μ : Measure (Signal d))
    [IsFiniteMeasure μ] {W : Set (Signal d × Signal d)} (hW : MeasurableSet W) (T : Set (Signal d)) :
    Matrix.PosSemidef (∫ x in T, retainedAt p W x ∂μ) :=
  integral_posSemidef (retainedAt_integrable p (μ.restrict T) hW)
    (ae_of_all _ (retainedAt_posSemidef p hW))

/-- The conditional average for a source-dependent retained event, with the
denominator taken from the full source bin. -/
noncomputable def retainedConditionalBin (p : FiniteQuantumMeasurements d n)
    (μ : Measure (Signal d)) (W : Set (Signal d × Signal d)) (T : Set (Signal d)) :
    QuantumMatrix n :=
  (μ.real T)⁻¹ • Matrix.of (∫ x in T, retainedAt p W x ∂μ)

theorem retainedConditionalBin_bounds (p : FiniteQuantumMeasurements d n)
    (μ : Measure (Signal d)) [IsFiniteMeasure μ] {W : Set (Signal d × Signal d)}
    (hW : MeasurableSet W) {T : Set (Signal d)} (hp : 0 < μ.real T) :
    (retainedConditionalBin p μ W T).PosSemidef ∧ retainedConditionalBin p μ W T ≼ p.rho := by
  let ν := μ.restrict T
  let ρ : StateCoordinates n := fun i j => p.rho i j
  have hi := retainedAt_integrable p ν hW
  have hconst : Integrable (fun _ : Signal d => ρ) ν := integrable_const _
  have hdiff := integral_posSemidef (hconst.sub hi) (ae_of_all ν fun x => retainedAt_le_rho p hW x)
  have he := integral_sub hconst hi
  rw [integral_const] at he
  have hdiff' := (congrArg (fun Z : StateCoordinates n => Matrix.PosSemidef (Matrix.of Z)) he).mp hdiff
  have hmatrix : Matrix.of (ν.real univ • ρ - ∫ x, retainedAt p W x ∂ν) =
      μ.real T • p.rho - Matrix.of (∫ x, retainedAt p W x ∂ν) := by
    ext i j
    simp only [ν, Measure.real, Measure.restrict_apply_univ, ρ, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply]
  have hd := hmatrix ▸ hdiff'
  have hscaled := hd.smul (inv_nonneg.mpr hp.le)
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hp.ne', one_smul] at hscaled
  exact ⟨(retained_bin_posSemidef p μ hW T).smul (inv_nonneg.mpr hp.le), hscaled⟩

#print axioms retainedAt_measurable
#print axioms retained_bin_posSemidef
#print axioms retainedConditionalBin_bounds

end Journal.Testing
