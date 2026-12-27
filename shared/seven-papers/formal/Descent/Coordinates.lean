import Descent.Dyadic
import Descent.Odd

namespace Seven.Descent

open Seven.Mumford

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem intRootPolynomial_eval (a : Side) (z : R) :
    IPoly.eval z a.intRootPolynomial = QPoly.eval z a.rootPolynomial := by
  cases a <;> norm_num [Side.intRootPolynomial, Side.rootPolynomial, E, F, IPoly.eval, QPoly.eval,map_ofNat]

private theorem int_eval_as_rat (u : IPoly) (z : R) :
    QPoly.eval z (List.map (fun c : ℤ => (c : ℚ)) u) = IPoly.eval z u := by
  induction u with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons,IPoly.eval,QPoly.eval,ih,map_intCast]

/-- The dyadic generator satisfies the actual polynomial used for the unit-square table. -/
theorem dyadic_model_root {a : Side} {z : R} (hz : QPoly.eval z a.rootPolynomial = 0) :
    IPoly.eval (QPoly.eval z a.dyadicGenerator) a.dyadicModel = 0 := by
  rw [← int_eval_as_rat, ← QPoly.eval_comp]
  apply Eq.trans (QPoly.verify z hz (q := []) ?_) (QPoly.eval_nil z)
  cases a <;> decide +kernel

/-- Both choices of uniformizer satisfy the same quadratic equation. -/
theorem dyadic_uniformizer_relation {a : Side} {z : R} (hz : QPoly.eval z a.rootPolynomial = 0) :
    QPoly.eval z a.dyadicUniformizer ^ 2 = 2 * (QPoly.eval z a.dyadicUniformizer + 1) := by
  have check : oddIdentity a (QPoly.pow a.dyadicUniformizer 2)
      (QPoly.scale 2 (QPoly.add a.dyadicUniformizer [1])) = true := by
    cases a <;> decide +kernel
  simpa [map_ofNat] using oddIdentity_sound hz check

def eta19 : QPoly := [1,0,-1,1]
def eta79 : QPoly := [10,23,-17]

/-- Square multipliers comparing the two nonbranch Mumford inputs to the
    corresponding named elements in the quartic F. -/
theorem mumford_label19 {z : R} (hz : QPoly.eval z F = 0) :
    QPoly.eval (QPoly.eval z thetaF) P1.U =
      QPoly.eval z eta19 * QPoly.eval z [-6,-84/5,8/5,-14/5] ^ 2 := by
  have check : oddIdentity .B (QPoly.comp P1.U thetaF)
      (QPoly.mul eta19 (QPoly.pow [-6,-84/5,8/5,-14/5] 2)) = true := by decide +kernel
  simpa [QPoly.eval_comp] using oddIdentity_sound (a := .B) hz check

theorem mumford_label79 {z : R} (hz : QPoly.eval z F = 0) :
    QPoly.eval (QPoly.eval z thetaF) P2.U =
      QPoly.eval z eta79 * QPoly.eval z [0,-6,1,-1] ^ 2 := by
  have check : oddIdentity .B (QPoly.comp P2.U thetaF)
      (QPoly.mul eta79 (QPoly.pow [0,-6,1,-1] 2)) = true := by decide +kernel
  simpa [QPoly.eval_comp] using oddIdentity_sound (a := .B) hz check

end Seven.Descent
