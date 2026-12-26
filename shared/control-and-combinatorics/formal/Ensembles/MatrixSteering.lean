import Ensembles.FinitePureAssembly

namespace Journal.Gaussian

open scoped Matrix Matrix.Norms.Elementwise ComplexOrder

private theorem zero_column_of_diag_dominates {n : ℕ} {eigen : Fin n → ℝ}
    {S : QuantumMatrix n} (hS : S.PosSemidef)
    (hdom : (Matrix.diagonal (fun i => (eigen i : ℂ)) - S).PosSemidef)
    {i : Fin n} (hi : eigen i = 0) (j : Fin n) : S j i = 0 := by
  classical
  have he := hdom.re_dotProduct_nonneg (Pi.single i 1)
  have hs := hS.re_dotProduct_nonneg (Pi.single i 1)
  have h0 : (S i i).re = 0 := by
    simp [Matrix.mulVec_single, hi] at he hs
    linarith
  have hdiag : S i i = 0 := Complex.ext h0 (by
    have hh := congrFun (congrFun hS.isHermitian i) i
    change star (S i i) = S i i at hh
    have him := congrArg Complex.im hh
    simp at him ⊢
    linarith)
  have hz : S *ᵥ (Pi.single i 1) = 0 :=
    hS.dotProduct_mulVec_zero_iff.1 (by simp [Matrix.mulVec_single, hdiag])
  simpa [Matrix.mulVec_single] using congrFun hz j

/-- The singular part of a density matrix carries no mass in a positive
assemblage dominated by that density. -/
private theorem support_compress_eq {n : ℕ} {eigen : Fin n → ℝ}
    {S : QuantumMatrix n} (hS : S.PosSemidef)
    (hdom : (Matrix.diagonal (fun i => (eigen i : ℂ)) - S).PosSemidef) :
    let P := Matrix.diagonal (fun i => if eigen i = 0 then (0 : ℂ) else 1)
    P * S * P = S := by
  classical
  dsimp only
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : eigen i = 0
  · have hr : S i j = 0 := by
      rw [← show star (S j i) = S i j from congrFun (congrFun hS.isHermitian i) j,
        zero_column_of_diag_dominates hS hdom hi, star_zero]
    simp [hi, hr]
  · by_cases hj : eigen j = 0
    · simp [hi, hj, zero_column_of_diag_dominates hS hdom hj i]
    · simp [hi, hj]

/-- A generalized square-root factor and normalized steering map.
The extra effect is entirely on the null space of the coefficient array. -/
structure DensitySteering {n : ℕ} (ρ : QuantumMatrix n) where
  amplitude : BipartiteAmplitude n n
  reduced : amplitude * amplitudeᴴ = ρ
  pullback : QuantumMatrix n →L[ℝ] QuantumMatrix n
  pullback_positive : ∀ S, Matrix.PosSemidef S → (pullback S).PosSemidef
  remainder : QuantumMatrix n
  remainder_positive : remainder.PosSemidef
  normalized : pullback ρ + remainder = 1
  steer_remainder : amplitudeSteer amplitude remainder = 0
  steer_pullback : ∀ S, Matrix.PosSemidef S → Matrix.PosSemidef (ρ - S) →
    amplitudeSteer amplitude (pullback S) = S

noncomputable def densitySteering {n : ℕ} {ρ : QuantumMatrix n} (hρ : ρ.PosSemidef) :
    DensitySteering ρ := by
  classical
  let U : QuantumMatrix n := hρ.isHermitian.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hρ.isHermitian.eigenvectorUnitary.property
  have hU' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hρ.isHermitian.eigenvectorUnitary.property
  let eigen := hρ.isHermitian.eigenvalues
  let L := Matrix.diagonal (fun i => (eigen i : ℂ))
  have heigen (i : Fin n) : 0 ≤ eigen i := hρ.eigenvalues_nonneg i
  have hdiag : ρ = U * L * Uᴴ := by
    exact hρ.isHermitian.spectral_theorem
  let R := Matrix.diagonal (fun i => (Real.sqrt (eigen i) : ℂ))
  let T := Matrix.diagonal (fun i => ((Real.sqrt (eigen i))⁻¹ : ℂ))
  let P := Matrix.diagonal (fun i => if eigen i = 0 then (0 : ℂ) else 1)
  let C := Matrix.diagonal (fun i => if eigen i = 0 then (1 : ℂ) else 0)
  have hRH : Rᴴ = R := by simp [R, Matrix.diagonal_conjTranspose]
  have hTH : Tᴴ = T := by simp [T, Matrix.diagonal_conjTranspose]
  have hPT : Pᵀ = P := by simp [P]
  have hCT : Cᵀ = C := by simp [C]
  have hR2 : R * R = L := by
    dsimp only [R, L]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt (heigen i))
  have hRT : R * T = P := by
    dsimp only [R, T, P]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : eigen i = 0
    · simp [hi]
    · have hs : Real.sqrt (eigen i) ≠ 0 :=
        (Real.sqrt_pos.2 (lt_of_le_of_ne (heigen i) (fun h => hi h.symm))).ne'
      simp [hi, hs]
  have hTR : T * R = P := by
    rw [← hRT]
    simp [R, T, Matrix.diagonal_mul_diagonal, mul_comm]
  have hPP : P * P = P := by
    simp only [P, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  have hPC : P + C = 1 := by
    dsimp only [P, C]
    rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : eigen i = 0 <;> simp [hi]
  have hRC : R * C = 0 := by
    dsimp only [R, C]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1
    funext i
    by_cases hi : eigen i = 0 <;> simp [hi]
  let D := U * R
  let G := T * Uᴴ
  have hDH : Dᴴ = R * Uᴴ := by simp [D, Matrix.conjTranspose_mul, hRH]
  have hGH : Gᴴ = U * T := by simp [G, Matrix.conjTranspose_mul, hTH]
  have hGD : G * D = P := by
    calc
      _ = T * (Uᴴ * U) * R := by simp [G, D, mul_assoc]
      _ = P := by rw [hU, mul_one, hTR]
  have hDred : D * Dᴴ = ρ := by
    rw [hDH, hdiag, ← hR2]
    dsimp only [D]
    simp only [mul_assoc]
  let F : QuantumMatrix n →L[ℝ] QuantumMatrix n :=
    ({ toFun := fun S => (G * S * Gᴴ)ᵀ
       map_add' := by intro A B; simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
       map_smul' := by intro r A; simp [Matrix.transpose_smul] } :
      QuantumMatrix n →ₗ[ℝ] QuantumMatrix n).toContinuousLinearMap
  refine ⟨D, hDred, F, ?_, C, ?_, ?_, ?_, ?_⟩
  · intro S hS
    exact (hS.mul_mul_conjTranspose_same G).transpose
  · apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ if eigen i = 0 then 1 else 0
    split_ifs <;> simp
  · change (G * ρ * Gᴴ)ᵀ + C = 1
    rw [← hDred]
    have hGG : G * (D * Dᴴ) * Gᴴ = (G * D) * (G * D)ᴴ := by
      rw [Matrix.conjTranspose_mul G D]
      simp only [mul_assoc]
    rw [hGG, hGD, show Pᴴ = P by
      simp only [P, Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      split_ifs <;> simp_all, hPP, hPT, hPC]
  · have hDC : D * C = 0 := by
      change (U * R) * C = 0
      rw [mul_assoc, hRC, mul_zero]
    rw [amplitudeSteer_apply, hCT, hDC, zero_mul]
  · intro S hS hdom
    let M := Uᴴ * S * U
    have hM : M.PosSemidef := hS.conjTranspose_mul_mul_same U
    have hdomM : (L - M).PosSemidef := by
      have h := hdom.conjTranspose_mul_mul_same U
      rw [Matrix.mul_sub, Matrix.sub_mul, hdiag] at h
      have hh : Uᴴ * (U * L * Uᴴ) * U = L := by
        calc
          _ = (Uᴴ * U) * L * (Uᴴ * U) := by simp only [mul_assoc]
          _ = L := by simp [hU]
      rw [hh] at h
      exact h
    have hMS : P * M * P = M := support_compress_eq hM hdomM
    rw [amplitudeSteer_apply]
    change D * ((G * S * Gᴴ)ᵀ)ᵀ * Dᴴ = S
    rw [Matrix.transpose_transpose, hDH, hGH]
    calc
      _ = U * (R * T * M * (T * R)) * Uᴴ := by simp only [D, G, M, mul_assoc]
      _ = U * M * Uᴴ := by rw [hRT, hTR, hMS]
      _ = S := by
        calc
          _ = (U * Uᴴ) * S * (U * Uᴴ) := by simp only [M, mul_assoc]
          _ = S := by simp [hU']

#print axioms densitySteering

end Journal.Gaussian
