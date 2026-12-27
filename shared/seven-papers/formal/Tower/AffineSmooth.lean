import Tower.AffinePicard
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Ring

namespace Seven.Tower.Jacobian
open Polynomial
noncomputable section
variable (K : Type) [Field K] [CharZero K]

def leftBez : K[X] :=
  -21082525*X^3 + 1289352395*X^2 + 3406758425*X + 1645322777
def rightBez : K[X] :=
  4216505*X^4 - 321961355*X^3 - 1174545877*X^2 - 961913369*X - 76775424

theorem curve_bezout :
    leftBez K * curve K + rightBez K * derivative (curve K) = 5451055104 := by
  simp [curve,leftBez,rightBez,derivative_mul,map_ofNat]
  ring

theorem smooth : (curve K).Separable := by
  have hn : (5451055104:K) ≠ 0 := by norm_num
  refine ⟨C (5451055104:K)⁻¹ * leftBez K,C (5451055104:K)⁻¹ * rightBez K,?_⟩
  rw [mul_assoc,mul_assoc,← mul_add,curve_bezout]
  rw [← show C (5451055104:K) = 5451055104 by rw [map_ofNat],← map_mul,inv_mul_cancel₀ hn,map_one]

theorem curve_squarefree : Squarefree (curve K) := (smooth K).squarefree

end
#print axioms curve_squarefree
end Seven.Tower.Jacobian
