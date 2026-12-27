import Quantum.Codes
import Quantum.Family
import Quantum.Fourier

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix

namespace Quantum

variable {d : ℕ} [NeZero d]
variable {κ : Type} [Fintype κ] [DecidableEq κ]

noncomputable def maximallyMixed (I : Type) [Fintype I] [DecidableEq I] : Sq I :=
  ((Fintype.card I : ℂ)⁻¹) • 1

theorem mixed_posDef (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (maximallyMixed I).PosDef := by
  have h : (0 : ℝ) < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [maximallyMixed, ← diagonal_one, ← diagonal_smul]
  refine PosDef.diagonal ?_
  intro i
  change (0 : ℂ) < (Fintype.card I : ℂ)⁻¹ * 1
  rw [mul_one]
  simpa using (RCLike.ofReal_pos (K := ℂ)).mpr (inv_pos.mpr h)

theorem trace_mixed (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    trace (maximallyMixed I) = 1 := by
  rw [maximallyMixed, trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀]
  exact_mod_cast Fintype.card_ne_zero

theorem gram_posDef {I : Type} [Fintype I] [DecidableEq I]
    {A : Sq I} (hA : IsUnit A) : (Aᴴ * A).PosDef := by
  simpa [Matrix.star_eq_conjTranspose] using
    (hA.posDef_star_left_conjugate_iff.mpr (PosDef.one : (1 : Sq I).PosDef))

/-- Explicit generalized DSW code with d raised to the number of coordinates messages. -/
noncomputable def near_generalized_code {ε : ℝ} (hε : ε ≠ 0) :
    GeneralizedCode (power (κ := κ) (graphNear d ε)) (κ → Fin d) (κ → Fin d) Unit := by
  let P := tensor (fun _ : κ => columns (d := d) ε)
  let Q := tensor (fun _ : κ => (columns (d := d) ε)⁻¹)
  let U (m : κ → Fin d) := tensor (fun k => phaseMatrix (m k))
  obtain ⟨hpq,hqp⟩ := columns_cancel (d := d) hε
  have hQP : Q * P = 1 := tensor_inverse hqp
  have hP : IsUnit P := isUnit_iff_exists_inv.mpr ⟨Q, tensor_inverse hpq⟩
  have hU (m : κ → Fin d) : IsUnit (U m) := by
    apply isUnit_iff_exists_inv'.mpr
    refine ⟨(U m)ᴴ, ?_⟩
    simp [U, tensor_mul, phase_inv]
  refine ⟨maximallyMixed _, mixed_posDef _, trace_mixed _, fun m _ => P * U m, ?_, ?_⟩
  · intro m
    simpa using gram_posDef (hP.mul (hU m))
  · intro m l hml j k
    change _ ∈ perp (power (congrGraph _ (graphZero (Fin d))))
    rw [mem_perp_power_congrGraph]
    change Q * ((P * U m) * maximallyMixed _ * (P * U l)ᴴ) * Qᴴ ∈
      perp (power (κ := κ) (graphZero (Fin d)))
    have he : Q * ((P * U m) * maximallyMixed _ * (P * U l)ᴴ) * Qᴴ =
        (Fintype.card (κ → Fin d) : ℂ)⁻¹ • (U m * (U l)ᴴ) := by
      rw [conjTranspose_mul, maximallyMixed, Matrix.mul_smul, smul_mul_assoc,
        Matrix.mul_smul, smul_mul_assoc, Matrix.mul_one]
      congr 1
      have h' : Pᴴ * Qᴴ = 1 := by simpa using congrArg conjTranspose hQP
      calc
        _ = (Q * P) * (U m * (U l)ᴴ) * (Pᴴ * Qᴴ) := by simp [Matrix.mul_assoc]
        _ = _ := by rw [hQP, h', one_mul, mul_one]
    rw [he]
    exact Submodule.smul_mem _ _ (tensor_phase_cross_perp m l hml)

theorem near_unassisted_exact {ε : ℝ} (hε : ε ≠ 0) :
    Unassisted (power (κ := κ) (graphNear d ε)) Unit ∧
      ∀ M : Type, Unassisted (power (κ := κ) (graphNear d ε)) M → Subsingleton M :=
  ⟨one_unassisted _, fun _ => no_two_unassisted (fun _ _ => no_outer_perp_near hε)⟩

end Quantum

#print axioms Quantum.near_generalized_code
#print axioms Quantum.near_unassisted_exact
