import Article.Blocks

namespace OrthoColor
open Finset
open scoped Matrix
noncomputable section
set_option maxHeartbeats 750000

variable {n d : ℕ} {i j : Fin n}
namespace Blocks
variable {S : Solution n d} {Q : Fin n → Op d} (H : Blocks S Q)
include H

theorem off (hn : 8 ≤ n) (ij : i ≠ j) : S.X i j * Q i = Q j * S.X i j := by
  have e : Q j * S.X i j * Q j = 0 := by rw [S.sym]; exact H.diag hn ij.symm
  calc
    S.X i j * Q i = (Q i + Q j) * S.X i j * Q i := by rw [H.left_support ij]
    _ = Q j * S.X i j * Q i := by rw [add_mul,add_mul,H.diag hn ij,zero_add]
    _ = Q j * S.X i j * (Q i + Q j) := by rw [mul_add,e,add_zero]
    _ = Q j * S.X i j := by rw [mul_assoc,H.support ij]

/-- The two blocks are mutually inverse adjoints on the two ranges. -/
theorem partial_unitary (hn : 8 ≤ n) (ij : i ≠ j) :
    let U := S.X i j * Q i
    Uᴴ * U = Q i ∧ U * Uᴴ = Q j := by
  intro U
  constructor
  · unfold U
    rw [Matrix.conjTranspose_mul,H.herm,S.herm,mul_assoc,←mul_assoc (S.X i j),H.square _ _ ij,
      add_mul,H.orth _ _ ij.symm,H.idem,add_zero,H.idem]
  · unfold U
    rw [H.off hn ij,Matrix.conjTranspose_mul,H.herm,S.herm,mul_assoc,
      ←mul_assoc (S.X i j),H.square _ _ ij,add_mul,H.orth _ _ ij,H.idem,zero_add,H.idem]

theorem equal_trace (hn : 8 ≤ n) (i j : Fin n) : (Q i).trace = (Q j).trace := by
  by_cases ne : i = j
  · rw [ne]
  obtain ⟨a,b⟩ := H.partial_unitary hn ne
  exact a.symm ▸ b.symm ▸ Matrix.trace_mul_comm _ _

theorem trace_rank (i : Fin n) :
    (Q i).trace = (Module.finrank ℂ (LinearMap.range (Q i).mulVecLin) : ℂ) := by
  have p : IsIdempotentElem (Q i).mulVecLin := by
    change (Q i).mulVecLin.comp (Q i).mulVecLin = (Q i).mulVecLin
    exact (Matrix.mulVecLin_mul (Q i) (Q i)).symm.trans (congrArg Matrix.mulVecLin (H.idem i))
  rw [←Matrix.trace_mulVecLin_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ p).trace

theorem dimension (hn : 8 ≤ n) (i : Fin n) :
    d = n * Module.finrank ℂ (LinearMap.range (Q i).mulVecLin) := by
  have e := congrArg Matrix.trace H.total
  rw [Matrix.trace_sum,Matrix.trace_one,Fintype.card_fin] at e
  rw [sum_congr rfl (g:=fun _ => (Q i).trace) (fun j _ => H.equal_trace hn j i),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,H.trace_rank] at e
  exact_mod_cast e.symm
end Blocks

theorem necessary (dn : 4 ∣ n) (hn : 12 ≤ n) (h : Admits n d n) : n ∣ d := by
  obtain ⟨C⟩ := h
  let i : Fin n := ⟨0,by omega⟩
  let S := C.solution dn hn i
  obtain ⟨Q,hQ⟩ := S.blocks (dvd_trans (by decide : 2 ∣ 4) dn) (by omega)
  exact ⟨_,hQ.dimension (by omega) i⟩

#print axioms necessary
end
end OrthoColor
