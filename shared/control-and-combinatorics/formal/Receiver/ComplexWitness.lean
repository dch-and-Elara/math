import Cell.Certificate
import Mathlib.Analysis.Matrix.Order

namespace Journal.Receiver

open Matrix
open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.Elementwise

abbrev Label := Fin 120
abbrev Q := Matrix (Fin 5) (Fin 5) ℂ

/-- Embed the real certificate in the complex operator space of the Born kernel. -/
noncomputable def complexify : Cell.ReceiverMatrix →+* Q := Complex.ofRealHom.mapMatrix

theorem complexify_conjTranspose (A : Cell.ReceiverMatrix) :
    (complexify A)ᴴ = complexify Aᴴ := by
  ext j k
  simp [complexify, RingHom.mapMatrix_apply]

@[simp] theorem complexify_trace (A : Cell.ReceiverMatrix) :
    (complexify A).trace = (A.trace : ℂ) := by
  simp [complexify, RingHom.mapMatrix_apply, Matrix.trace]

open scoped Matrix.Norms.L2Operator in
theorem complexify_positive {A : Cell.ReceiverMatrix} (hA : A.PosSemidef) :
    (complexify A).PosSemidef := by
  let C := CFC.sqrt A
  have hc : Cᴴ = C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hsq : C * C = A := CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)
  have h := Matrix.posSemidef_conjTranspose_mul_self (complexify C)
  rwa [complexify_conjTranspose, hc, ← map_mul, hsq] at h

noncomputable def rho : Q := complexify Cell.receiver
noncomputable def purification : Q := complexify Cell.amplitude
noncomputable def projector (i : Label) : Q := complexify (Cell.projection i)
noncomputable def activeState (i : Label) : Q := complexify (Cell.substate i)
noncomputable def senderEffect (i : Label) : Q := complexify (Cell.activationEffect i)

theorem rho_posDef : rho.PosDef := by
  rw [rho, Cell.receiver]
  change (Matrix.diagonal Cell.spectrum |>.map Complex.ofRealHom).PosDef
  rw [Matrix.diagonal_map (map_zero _)]
  exact Matrix.posDef_diagonal_iff.mpr (fun k => by
    simpa using (show (0 : ℂ) < (Cell.spectrum k : ℂ) by exact_mod_cast Cell.spectrum_pos k))

theorem rho_trace : rho.trace = 1 := by simp [rho, Cell.receiver_trace]

theorem rho_rank : rho.rank = 5 := by
  apply Matrix.rank_of_det_ne_zero
  change (Complex.ofRealHom.mapMatrix Cell.receiver).det ≠ 0
  rw [← RingHom.map_det]
  apply (map_ne_zero Complex.ofRealHom).mpr
  rw [Cell.receiver, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => (Cell.spectrum_pos k).ne')

theorem purification_reduced : purificationᴴ * purification = rho := by
  rw [purification, complexify_conjTranspose, ← map_mul, rho]
  apply congrArg complexify
  exact Cell.amplitude_reduced_state

theorem purification_rank : purification.rank = 5 := by
  apply Matrix.rank_of_det_ne_zero
  rw [purification]
  change (Complex.ofRealHom.mapMatrix Cell.amplitude).det ≠ 0
  rw [← RingHom.map_det]
  apply (map_ne_zero Complex.ofRealHom).mpr
  rw [Cell.amplitude, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => (Real.sqrt_pos.mpr (Cell.spectrum_pos k)).ne')

theorem projector_positive (i : Label) : (projector i).PosSemidef :=
  complexify_positive (Cell.projection_psd i)

@[simp] theorem projector_square (i : Label) : projector i * projector i = projector i := by
  rw [projector, ← map_mul, Cell.projection_idempotent]

theorem projector_adjoint (i : Label) : (projector i)ᴴ = projector i :=
  (projector_positive i).isHermitian.eq

theorem projector_rank (i : Label) : (projector i).rank = 1 := by
  let v (k : Fin 5) : ℂ := Cell.ray i k
  have hP : projector i = vecMulVec v v := by
    ext j k
    simp [projector, Cell.projection, complexify, RingHom.mapMatrix_apply, vecMulVec_apply, v]
  have hunit : v ⬝ᵥ v = 1 := by
    rw [← trace_vecMulVec, ← hP, projector, complexify_trace, Cell.projection_trace]
    simp
  have hle : (projector i).rank ≤ 1 := by
    rw [hP]
    exact Matrix.rank_vecMulVec_le v v
  refine le_antisymm hle ?_
  change 0 < (projector i).rank
  rw [← Matrix.finrank_range_mulVecLin]
  have hv : v ∈ (projector i).mulVecLin.range := by
    refine ⟨v, ?_⟩
    change projector i *ᵥ v = v
    simp [hP, hunit, vecMulVec_mulVec]
  refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, ?_⟩
  intro hz
  have he : v = 0 := congrArg Subtype.val hz
  simp [he] at hunit

theorem projector_conflict {a : ℝ} (hc : Cell.SteeringCertificate a) {i j : Label}
    (h : Cell.StrictConflict a i j) : projector i * projector j = 0 := by
  rw [projector, projector, ← map_mul, hc.conflict_orthogonal i j h, map_zero]

theorem projector_swap_zero {i j : Label} (h : projector i * projector j = 0) :
    projector j * projector i = 0 := by
  have he := congrArg Matrix.conjTranspose h
  simpa only [Matrix.conjTranspose_mul, projector_adjoint, Matrix.conjTranspose_zero] using he

theorem activeState_positive (i : Label) : (activeState i).PosSemidef :=
  complexify_positive (Cell.substate_psd i)

theorem inactiveState_positive (i : Label) : (rho - activeState i).PosSemidef := by
  rw [rho, activeState, ← map_sub]
  exact complexify_positive (Cell.substate_dominated i)

@[simp] theorem state_mul_projector (i : Label) : activeState i * projector i = activeState i := by
  rw [activeState, projector, ← map_mul, (Cell.projection_fixes_substate i).2]

theorem senderEffect_positive (i : Label) : (senderEffect i).PosSemidef :=
  complexify_positive (Cell.activationEffect_psd i)

theorem senderEffect_complement_positive (i : Label) : (1 - senderEffect i).PosSemidef := by
  rw [senderEffect, ← map_one complexify, ← map_sub]
  exact complexify_positive (Cell.inactiveEffect_psd i)

theorem activeState_from_pure (i : Label) :
    purification * (senderEffect i)ᵀ * purificationᴴ = activeState i := by
  have ht : (senderEffect i)ᵀ = complexify (Cell.activationEffect i)ᵀ := rfl
  rw [ht, purification, complexify_conjTranspose, ← map_mul, ← map_mul, activeState]
  apply congrArg complexify
  rw [show Cell.amplitudeᴴ = Cell.amplitude from Cell.amplitude_transpose]
  exact Cell.activation_steers i

theorem inactiveState_from_pure (i : Label) :
    purification * (1 - senderEffect i)ᵀ * purificationᴴ = rho - activeState i := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub, Matrix.sub_mul, mul_one,
    activeState_from_pure]
  have h : purificationᴴ = purification := by
    rw [purification, complexify_conjTranspose]
    exact congrArg complexify Cell.amplitude_transpose
  have hprod : purification * purificationᴴ = rho := by
    calc
      _ = purificationᴴ * purification := by simp only [h]
      _ = rho := purification_reduced
  rw [hprod]

@[simp] theorem active_trace (i : Label) : (activeState i).trace.re = Cell.activationWeight := by
  simp [activeState, Cell.substate_trace]

@[simp] theorem rho_projector_trace (i : Label) :
    (rho * projector i).trace.re = Cell.receiverWeight := by
  rw [rho, projector, ← map_mul, complexify_trace, Complex.ofReal_re, Cell.receiver_projection_trace]

#print axioms rho_posDef
#print axioms rho_rank
#print axioms purification_rank
#print axioms projector_rank
#print axioms activeState_from_pure
#print axioms inactiveState_from_pure
#print axioms projector_conflict

end Journal.Receiver
