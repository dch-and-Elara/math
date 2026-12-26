import Planar.Correction
import Planar.Repair
import Mathlib.Data.Fintype.EquivFin

namespace Journal.Planar

open Matrix Journal.Shorting Journal.KernelBound
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {I n : Type*} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]

/-- Ordered trace-norm error for the actual positive steering states. -/
noncomputable def repairError (conflict : I → I → Prop) (τ : I → Mat n) : ℝ :=
  orderedOverlap conflict (fun i => CFC.sqrt (τ i))

omit [DecidableEq I] in
theorem repairError_nonneg (conflict : I → I → Prop) (τ : I → Mat n) :
    0 ≤ repairError conflict τ := orderedOverlap_nonneg _ _

/-- The finite-matrix repair of §8.1, with its actual ordered trace-norm
error and the stated reference-trace budget. -/
theorem finite_matrix_repair (conflict : I → I → Prop)
    (hs : ∀ i j, conflict i j ↔ conflict j i)
    (ρ : Mat n) (τ : I → Mat n) (hρ : ρ.PosSemidef)
    (hτ : ∀ i, (τ i).PosSemidef) (hdom : ∀ i, τ i ≤ ρ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (ρ' : Mat (n ⊕ (I × n))) (τ' : I → Mat (n ⊕ (I × n))),
      ρ'.PosSemidef ∧ (∀ i, (τ' i).PosSemidef ∧ τ' i ≤ ρ' ∧ (τ i).trace.re ≤ (τ' i).trace.re) ∧
      (∀ i j, i ≠ j → conflict i j → τ' i * τ' j = 0) ∧
      ρ'.trace.re = (1 + κ) * ρ.trace.re + (1 + κ⁻¹) * repairError conflict τ := by
  classical
  let e := Fintype.equivFin I
  let : LinearOrder I := LinearOrder.lift' e e.injective
  let U := fun i => CFC.sqrt (τ i)
  let C := gramCorrection conflict U
  obtain ⟨ρ', τ', hρ', hτ', horth, hcost⟩ :=
    repair_of_correction conflict ρ τ hρ hτ hdom C (gramCorrection_posSemidef _ _)
      (fun i j hij hh => by
        simpa only [C, U, (CFC.sqrt_nonneg (τ i)).posSemidef.isHermitian.eq] using
          gramCorrection_cancel conflict hs U i j hij hh) hκ
  exact ⟨ρ', τ', hρ', hτ', horth, hcost.trans (by rw [show C.trace.re = repairError conflict τ from
    gramCorrection_trace conflict hs U])⟩

#print axioms Journal.Planar.finite_matrix_repair

end Journal.Planar
