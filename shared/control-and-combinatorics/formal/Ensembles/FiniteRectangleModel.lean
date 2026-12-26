import Ensembles.FiniteMixedAssembly

namespace Journal.Gaussian

open MeasureTheory Set UniformSpace
open scoped ComplexOrder Matrix Matrix.Norms.Elementwise ENNReal TensorProduct InnerProductSpace

private noncomputable def groupedWeight {ι : Type*} (w : ℕ → ℝ) (g : ℕ → ι) (j : ι) : ℝ :=
  ∑' i : g ⁻¹' {j}, w i

private theorem groupedWeight_nonneg {ι : Type*} {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (g : ℕ → ι) (j : ι) : 0 ≤ groupedWeight w g j :=
  tsum_nonneg (fun i => hw i)

private theorem groupedWeight_sum {ι : Type*} [Fintype ι] {w : ℕ → ℝ}
    (hw : HasSum w 1) (g : ℕ → ι) : ∑ j, groupedWeight w g j = 1 := by
  simpa [groupedWeight, tsum_fintype] using (hw.tsum_fiberwise g).tsum_eq

private theorem groupedWeight_expectation {ι : Type*} [Fintype ι]
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {w : ℕ → ℝ} (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i)
    (g : ℕ → ι) (ψ : ι → L) (hψ : ∀ j, ‖ψ j‖ = 1) (T : L →L[ℂ] L) :
    ensembleExpectation w (ψ ∘ g) T =
      ∑ j, (groupedWeight w g j : ℂ) * ⟪ψ j, T (ψ j)⟫_ℂ := by
  have hs := summable_ensembleExpectation hw hw0 (fun i => hψ (g i)) T
  change Summable (fun i => (w i : ℂ) * ⟪ψ (g i), T (ψ (g i))⟫_ℂ) at hs
  have he := (hs.hasSum.tsum_fiberwise g).tsum_eq
  rw [tsum_fintype] at he
  simp only [ensembleExpectation, Function.comp_apply]
  rw [← he]
  apply Finset.sum_congr rfl
  intro j hj
  have hgj (i : g ⁻¹' {j}) : g (i : ℕ) = j := i.property
  simp only [hgj, groupedWeight, Complex.ofReal_tsum]
  rw [tsum_mul_right]

section
variable {E F H K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem compressedTensor_trace {d m n : ℕ} (P : WeakLocalPOVM d H)
    (Q : WeakLocalPOVM d K) (e : E →ₗᵢ[ℂ] H) (f : F →ₗᵢ[ℂ] K)
    (b : OrthonormalBasis (Fin n) ℂ E) (c : OrthonormalBasis (Fin m) ℂ F)
    (ψ : E ⊗[ℂ] F) (x y : Signal d) (s t : Set (Signal d)) :
    let v : TensorHilbert H K := (TensorProduct.mapL e.toContinuousLinearMap f.toContinuousLinearMap ψ :
      H ⊗[ℂ] K)
    (amplitudeSteer (tensorAmplitude b c ψ) ((P.compressMatrix e b).outcome x s) *
      (Q.compressMatrix f c).outcome y t).trace =
      ⟪v, completedEffect (P.effect x s) (Q.effect y t) v⟫_ℂ := by
  dsimp only
  rw [amplitudeSteer_apply, P.compressMatrix_eq_toMatrix e b x s,
    Q.compressMatrix_eq_toMatrix f c y t, ← tensorExpectation_eq_reduced_trace b c ψ,
    tensor_compressEffect_inner, completedEffect, ContinuousLinearMap.completion_apply_coe,
    Completion.inner_coe]

end

/-- A single finite matrix strategy approximates the normal Born law
uniformly over all observations and Borel rectangles. It preserves
any pair of local Borel sets whose POVM effects are identities. -/
theorem NormalTensorPolicy.finite_rectangle_approx {d : ℕ} (p : NormalTensorPolicy d)
    {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (q : FiniteQuantumPolicy d m),
      (∀ x y s t, MeasurableSet s → MeasurableSet t →
        q.joint (x, y) (s ×ˢ t) ≤ p.toNonSignaling.joint (x, y) (s ×ˢ t) + ENNReal.ofReal η) ∧
      (∀ x y s t, MeasurableSet s → MeasurableSet t →
        p.alice.effect x s = 1 → p.bob.effect y t = 1 → q.joint (x, y) (s ×ˢ t) = 1) := by
  classical
  obtain ⟨E, F, hE, hF, φ, hφfinite, hφ, happrox⟩ := p.state.finite_local_approx hη
  let : Module.Finite ℂ E := hE
  let : Module.Finite ℂ F := hF
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  let b := stdOrthonormalBasis ℂ E
  let c := stdOrthonormalBasis ℂ F
  let e := E.subtypeₗᵢ
  let f := F.subtypeₗᵢ
  let ι := Set.range φ
  let : Fintype ι := hφfinite.fintype
  let g (i : ℕ) : ι := ⟨φ i, Set.mem_range_self i⟩
  let ψ (j : ι) : E ⊗[ℂ] F := j.1
  have hψ (j : ι) : ‖ψ j‖ = 1 := by
    obtain ⟨i, hi⟩ := j.2
    change ‖j.1‖ = 1
    rw [← hi]
    exact hφ i
  let w := groupedWeight p.state.weight g
  let D (j : ι) := tensorAmplitude b c (ψ j)
  let A := p.alice.compressMatrix e b
  let B := p.bob.compressMatrix f c
  let q := (finiteMixedMeasurements w (groupedWeight_nonneg p.state.weight_nonneg g)
    (groupedWeight_sum p.state.weight_sum g) D (fun j => tensorAmplitude_norm b c (hψ j))
    A B (p.alice.compressMatrix_total e b) (p.bob.compressMatrix_total f c)).toPolicy
  let lift (v : E ⊗[ℂ] F) : TensorHilbert p.leftSpace.carrier p.rightSpace.carrier :=
    (TensorProduct.mapL e.toContinuousLinearMap f.toContinuousLinearMap v :
      p.leftSpace.carrier ⊗[ℂ] p.rightSpace.carrier)
  have hlift_eq (v : E ⊗[ℂ] F) : lift v =
      ((TensorProduct.mapIncl E F v : p.leftSpace.carrier ⊗[ℂ] p.rightSpace.carrier) :
        TensorHilbert p.leftSpace.carrier p.rightSpace.carrier) := by
    dsimp only [lift]
    rw [TensorProduct.mapL_apply]
    rfl
  have hlift (j : ι) : ‖lift (ψ j)‖ = 1 := by
    rw [hlift_eq, Completion.norm_coe]
    exact ((TensorProduct.mapInclIsometry E F).norm_map _).trans (hψ j)
  have hborn (x y : Signal d) (s t : Set (Signal d)) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      q.joint (x, y) (s ×ˢ t) = ENNReal.ofReal (ensembleExpectation p.state.weight (lift ∘ φ)
        (completedEffect (p.alice.effect x s) (p.bob.effect y t))).re := by
    let T := completedEffect (p.alice.effect x s) (p.bob.effect y t)
    have he := groupedWeight_expectation p.state.weight_sum.summable p.state.weight_nonneg
      g (lift ∘ ψ) hlift T
    change ensembleExpectation p.state.weight (lift ∘ φ) T = _ at he
    change q.joint (x, y) (s ×ˢ t) = ENNReal.ofReal (ensembleExpectation p.state.weight (lift ∘ φ) T).re
    rw [he]
    simp only [q, finiteMixedMeasurements_born_rectangle _ _ _ _ _ _ _ _ _ _ _ hs ht,
      D, A, B, compressedTensor_trace, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Function.comp_apply]
    rfl
  refine ⟨_, q, ?_, ?_⟩
  · intro x y s t hs ht
    rw [hborn x y s t hs ht, p.born_rectangle x y s t hs ht]
    let T := completedEffect (p.alice.effect x s) (p.bob.effect y t)
    have hT := completedEffect_contraction (p.alice.effect_norm_le_one x hs)
      (p.bob.effect_norm_le_one y ht)
    have h := happrox T hT
    simp only [← hlift_eq] at h
    let a := ensembleExpectation p.state.weight p.state.ket T
    let b := ensembleExpectation p.state.weight (lift ∘ φ) T
    change ‖a - b‖ < η at h
    change ENNReal.ofReal b.re ≤ ENNReal.ofReal a.re + ENNReal.ofReal η
    have hd : b.re ≤ a.re + η := by
      have h' := Complex.re_le_norm (b - a)
      rw [norm_sub_rev, Complex.sub_re] at h'
      linarith
    exact (ENNReal.ofReal_le_ofReal hd).trans ENNReal.ofReal_add_le
  · intro x y s t hs ht hAs hBt
    have ha : A.outcome x s = A.outcome x univ := by
      ext i j
      simp only [A, WeakLocalPOVM.compressMatrix_apply, hAs, p.alice.total]
    have hb : B.outcome y t = B.outcome y univ := by
      ext i j
      simp only [B, WeakLocalPOVM.compressMatrix_apply, hBt, p.bob.total]
    rw [show q.joint (x, y) (s ×ˢ t) =
      ENNReal.ofReal ((mixedSteer w D (A.outcome x s)) * B.outcome y t).trace.re from
        q.born_rectangle x y s t hs ht, ha, hb]
    have h := q.born_rectangle x y univ univ MeasurableSet.univ MeasurableSet.univ
    change q.joint (x, y) (univ ×ˢ univ) =
      ENNReal.ofReal ((mixedSteer w D (A.outcome x univ)) * B.outcome y univ).trace.re at h
    rw [Set.univ_prod_univ, measure_univ] at h
    exact h.symm

#print axioms NormalTensorPolicy.finite_rectangle_approx

end Journal.Gaussian
