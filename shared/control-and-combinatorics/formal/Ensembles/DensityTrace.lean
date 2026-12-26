import Ensembles.NormalDensityBridge

namespace Journal.Gaussian

open InnerProductSpace
open scoped InnerProductSpace ComplexOrder TensorProduct ENNReal

/-- The cyclic formula for the density expectation is the usual trace of
Tρ in every Hilbert basis. Absolute summability follows from Parseval
and the finite trace of ρ, including on nonseparable Hilbert spaces. -/
theorem NormalDensity.hasSum_trace_product {L : Type} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] (ρ : NormalDensity L)
    {ι : Type*} (c : HilbertBasis ι ℂ L) (T : L →L[ℂ] L) :
    HasSum (fun j => ⟪c j, T (ρ.operator (c j))⟫_ℂ) (ρ.expectation T) := by
  let b := ρ.basis
  change HasSum _ (∑' i, ⟪CFC.sqrt ρ.operator (b i), T (CFC.sqrt ρ.operator (b i))⟫_ℂ)
  generalize hRs : CFC.sqrt ρ.operator = R
  have hR : R.adjoint = R := hRs ▸ (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ.operator)).adjoint_eq
  have hRR (v : L) : R (R v) = ρ.operator v := by
    rw [← hRs]
    exact DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self ρ.operator ρ.positive.nonneg) v
  let f (i : ρ.basisIndex) (j : ι) := ⟪R (b i), c j⟫_ℂ * ⟪c j, T (R (b i))⟫_ℂ
  let g (ij : ρ.basisIndex × ι) :=
    ‖⟪c ij.2, R (b ij.1)⟫_ℂ‖ ^ 2 + ‖⟪c ij.2, T (R (b ij.1))⟫_ℂ‖ ^ 2
  have hg (i : ρ.basisIndex) :
      HasSum (fun j => g (i, j)) (‖R (b i)‖ ^ 2 + ‖T (R (b i))‖ ^ 2) := by
    change HasSum (fun j : ι => ‖⟪c j, R (b i)⟫_ℂ‖ ^ 2 + ‖⟪c j, T (R (b i))⟫_ℂ‖ ^ 2) _
    exact (c.hasSum_norm_inner_sq (R (b i))).add (c.hasSum_norm_inner_sq (T (R (b i))))
  have hnR (i : ρ.basisIndex) : ‖R (b i)‖ ^ 2 = (⟪b i, ρ.operator (b i)⟫_ℂ).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right, hR, hRR]
    rfl
  have hRsum : Summable (fun i => ‖R (b i)‖ ^ 2) := by simpa only [hnR] using ρ.trace_one.summable
  have hTsum : Summable (fun i => ‖T (R (b i))‖ ^ 2) := by
    refine (hRsum.mul_left (‖T‖ ^ 2)).of_norm_bounded (fun i => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  have hgf (i : ρ.basisIndex) : (∑' j, g (i, j)) = _ := (hg i).tsum_eq
  have hgs : Summable g := (summable_prod_of_nonneg (fun _ => by dsimp [g]; positivity)).2
    ⟨fun i => (hg i).summable, by simpa only [hgf] using hRsum.add hTsum⟩
  have hfs : Summable (Function.uncurry f) := hgs.of_norm_bounded (fun (i, j) => by
    change ‖⟪R (b i), c j⟫_ℂ * ⟪c j, T (R (b i))⟫_ℂ‖ ≤ _
    rw [norm_mul, norm_inner_symm]
    dsimp [g]
    nlinarith [sq_nonneg (‖⟪c j, R (b i)⟫_ℂ‖ - ‖⟪c j, T (R (b i))⟫_ℂ‖)])
  have hfrow (i : ρ.basisIndex) : ∑' j, f i j = ⟪R (b i), T (R (b i))⟫_ℂ :=
    c.tsum_inner_mul_inner _ _
  have hfcol (j : ι) : ∑' i, f i j = ⟪c j, T (ρ.operator (c j))⟫_ℂ := by
    calc
      _ = ∑' i, ⟪R.adjoint (T.adjoint (c j)), b i⟫_ℂ * ⟪b i, R (c j)⟫_ℂ := by
        apply tsum_congr
        intro i
        dsimp only [f]
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.adjoint_inner_right, hR, mul_comm]
      _ = ⟪R.adjoint (T.adjoint (c j)), R (c j)⟫_ℂ := b.tsum_inner_mul_inner _ _
      _ = _ := by rw [ContinuousLinearMap.adjoint_inner_left, hRR, ContinuousLinearMap.adjoint_inner_left]
  have hcS : Summable (fun j => ∑' i, f i j) :=
    (hfs.comp_injective (Equiv.prodComm ι ρ.basisIndex).injective).prod
  have h := hcS.hasSum
  rw [hfs.tsum_comm] at h
  simp only [hfcol, hfrow] at h
  exact h

theorem NormalDensity.expectation_eq_trace_product {L : Type} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] (ρ : NormalDensity L)
    {ι : Type*} (c : HilbertBasis ι ℂ L) (T : L →L[ℂ] L) :
    ρ.expectation T = ∑' j, ⟪c j, T (ρ.operator (c j))⟫_ℂ :=
  (ρ.hasSum_trace_product c T).tsum_eq.symm

#print axioms NormalDensity.hasSum_trace_product
#print axioms NormalDensity.expectation_eq_trace_product
#print axioms normalDensityValue_eq_quantumValue

end Journal.Gaussian
