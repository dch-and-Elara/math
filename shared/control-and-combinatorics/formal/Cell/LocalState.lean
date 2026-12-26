import Cell.Steering

namespace Journal.Cell

open Matrix
open scoped BigOperators Matrix

/-- Coefficient matrix of the normalized bipartite state in the Schmidt basis. -/
noncomputable def amplitude : ReceiverMatrix := diagonal (fun k => Real.sqrt (spectrum k))

theorem amplitude_squares : amplitude * amplitude = receiver := by
  rw [amplitude, diagonal_mul_diagonal, receiver]
  congr 1
  funext k
  rw [← sq, Real.sq_sqrt (spectrum_pos k).le]

theorem amplitude_transpose : amplitudeᵀ = amplitude := by simp [amplitude]

theorem amplitude_reduced_state : amplitudeᵀ * amplitude = receiver := by
  rw [amplitude_transpose, amplitude_squares]

theorem amplitude_normalized : (amplitudeᵀ * amplitude).trace = 1 := by
  rw [amplitude_reduced_state, receiver_trace]

theorem amplitude_rank : amplitude.rank = 5 := by
  apply Matrix.rank_of_det_ne_zero
  rw [amplitude, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => (Real.sqrt_pos.mpr (spectrum_pos k)).ne')

/-- Alice's activation ray is the normalized vector obtained by applying
    the inverse Schmidt amplitudes to Bob's target ray. -/
noncomputable def activationRay (i : Fin 120) (k : Fin 5) : ℝ :=
  Real.sqrt activationWeight * (ray i k / Real.sqrt (spectrum k))

noncomputable def activationEffect (i : Fin 120) : ReceiverMatrix :=
  vecMulVec (activationRay i) (activationRay i)

theorem activationRay_unit (i : Fin 120) : activationRay i ⬝ᵥ activationRay i = 1 := by
  calc
    _ = ∑ k, activationWeight * ((ray i k) ^ 2 / spectrum k) := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro k _
      rw [activationRay, ← sq, mul_pow, div_pow, Real.sq_sqrt (spectrum_pos k).le,
        Real.sq_sqrt activationWeight_pos.le]
    _ = 1 := by rw [← Finset.mul_sum, ray_dual_sum, activationWeight,
      one_div_mul_cancel denominator_pos.ne']

theorem activationEffect_psd (i : Fin 120) : (activationEffect i).PosSemidef := by
  simpa [activationEffect] using (posSemidef_vecMulVec_self_star (activationRay i))

theorem activationEffect_idempotent (i : Fin 120) :
    activationEffect i * activationEffect i = activationEffect i := by
  simp [activationEffect, vecMulVec_mul_vecMulVec, activationRay_unit]

theorem inactiveEffect_psd (i : Fin 120) : (1 - activationEffect i).PosSemidef := by
  have hh : (1 - activationEffect i : ReceiverMatrix).IsHermitian :=
    isHermitian_one.sub (activationEffect_psd i).isHermitian
  have he : (1 - activationEffect i) * (1 - activationEffect i) = 1 - activationEffect i := by
    simp [sub_mul, mul_sub, activationEffect_idempotent]
  have hp := posSemidef_conjTranspose_mul_self (1 - activationEffect i : ReceiverMatrix)
  rw [hh.eq, he] at hp
  exact hp

theorem activation_steers (i : Fin 120) :
    amplitude * (activationEffect i)ᵀ * amplitude = substate i := by
  rw [activationEffect, transpose_vecMulVec, mul_vecMulVec, vecMulVec_mul]
  ext k l
  have h (j : Fin 5) : Real.sqrt (spectrum j) * activationRay i j =
      Real.sqrt activationWeight * ray i j := by
    have hpos := (Real.sqrt_pos.mpr (spectrum_pos j)).ne'
    unfold activationRay
    field_simp
  simp only [amplitude, mulVec_diagonal, vecMul_diagonal, vecMulVec_apply, substate,
    Matrix.smul_apply, projection, smul_eq_mul]
  rw [mul_comm (activationRay i l), h, h]
  calc
    _ = Real.sqrt activationWeight ^ 2 * (ray i k * ray i l) := by ring
    _ = _ := by rw [Real.sq_sqrt activationWeight_pos.le]

theorem activation_measurement (i : Fin 120) :
    (activationEffect i).PosSemidef ∧ (1 - activationEffect i).PosSemidef ∧
    amplitude * (activationEffect i)ᵀ * amplitude = substate i :=
  ⟨activationEffect_psd i, inactiveEffect_psd i, activation_steers i⟩

#print axioms amplitude_normalized
#print axioms amplitude_rank
#print axioms activation_measurement

end Journal.Cell
