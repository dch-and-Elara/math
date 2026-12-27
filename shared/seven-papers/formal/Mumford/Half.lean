import Mumford.Bivariate
import Mumford.Curve
import Mumford.HalfData

open Polynomial
open scoped Polynomial

namespace Seven.Mumford

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def hExpression (P : MumfordPair) (n : QPoly) : BPoly :=
  BPoly.add (BPoly.lift P.V)
    (BPoly.mul (BPoly.lift P.U)
      (BPoly.add (BPoly.mul (BPoly.const BPoly.M) BPoly.X) (BPoly.const n)))

def wExpression (u v : QPoly) : BPoly := [v, u, [1]]

def halfResidual (P : MumfordPair) (n u v : QPoly) : BPoly :=
  BPoly.sub
    (BPoly.add (BPoly.pow (hExpression P n) 2) (BPoly.scale [P.A] (BPoly.lift f)))
    (BPoly.mul (BPoly.mul (BPoly.const (QPoly.pow BPoly.M 2)) (BPoly.lift P.U))
      (BPoly.pow (wExpression u v) 2))

section
variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem eval_hExpression (P : MumfordPair) (n : QPoly) (m x : R) :
    BPoly.eval m x (hExpression P n) =
      QPoly.eval x P.V + QPoly.eval x P.U * (m*x + QPoly.eval m n) := by
  simp [hExpression]

theorem eval_wExpression (u v : QPoly) (m x : R) :
    BPoly.eval m x (wExpression u v) = x^2 + QPoly.eval m u * x + QPoly.eval m v := by
  simp [wExpression, BPoly.eval]
  ring

theorem half_sound (P : MumfordPair) (D n u v : QPoly)
    (h : BPoly.zeroModulo D (halfResidual P n u v) = true)
    (m x : R) (hm : QPoly.eval m D = 0) :
    BPoly.eval m x (hExpression P n)^2 + algebraMap ℚ R P.A * QPoly.eval x f =
      m^2 * QPoly.eval x P.U * BPoly.eval m x (wExpression u v)^2 := by
  have hz := BPoly.eval_eq_zero_of_zeroModulo m x D (halfResidual P n u v) hm h
  simp only [halfResidual, BPoly.eval_sub, BPoly.eval_add, BPoly.eval_pow, BPoly.eval_scale,
    BPoly.eval_lift, BPoly.eval_mul, BPoly.eval_const, QPoly.eval_singleton, QPoly.eval_pow,
    BPoly.eval_M] at hz
  exact sub_eq_zero.mp hz

theorem half19_at_root (m x : R) (hm : QPoly.eval m octic19 = 0) :
    BPoly.eval m x (hExpression P1 n19)^2 + algebraMap ℚ R 19 * QPoly.eval x f =
      m^2 * QPoly.eval x P1.U * BPoly.eval m x (wExpression wLinear19 wConstant19)^2 :=
  half_sound P1 octic19 n19 wLinear19 wConstant19 (by decide +kernel) m x hm

theorem half1027_at_root (m x : R) (hm : QPoly.eval m octic1027 = 0) :
    BPoly.eval m x (hExpression P2 n1027)^2 + algebraMap ℚ R 1027 * QPoly.eval x f =
      m^2 * QPoly.eval x P2.U * BPoly.eval m x (wExpression wLinear1027 wConstant1027)^2 :=
  half_sound P2 octic1027 n1027 wLinear1027 wConstant1027 (by decide +kernel) m x hm

theorem eval_C (m : R) (p : QPoly) :
    QPoly.eval (Polynomial.C m) p = Polynomial.C (QPoly.eval m p) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [QPoly.eval, ih, map_mul, map_add]
    rfl
end

abbrev SlopeRing (D : QPoly) := AdjoinRoot (polynomial D)

noncomputable def slope (D : QPoly) : (SlopeRing D)[X] :=
  C (AdjoinRoot.root (polynomial D))

noncomputable def halfH (D : QPoly) (P : MumfordPair) (n : QPoly) : (SlopeRing D)[X] :=
  BPoly.eval (slope D) X (hExpression P n)

noncomputable def halfW (D u v : QPoly) : (SlopeRing D)[X] :=
  BPoly.eval (slope D) X (wExpression u v)

theorem slope_root (D : QPoly) : QPoly.eval (slope D) D = 0 := by
  rw [slope, eval_C, root_eval, map_zero]

/-- The polynomial identity in x over the rational algebra of the first octic. -/
theorem half19_identity :
    halfH octic19 P1 n19 ^ 2 + C (19 : SlopeRing octic19) * QPoly.eval X f =
      slope octic19 ^ 2 * QPoly.eval X P1.U * halfW octic19 wLinear19 wConstant19 ^ 2 :=
  half19_at_root (slope octic19) X (slope_root octic19)

/-- The polynomial identity in x over the rational algebra of the second octic. -/
theorem half1027_identity :
    halfH octic1027 P2 n1027 ^ 2 + C (1027 : SlopeRing octic1027) * QPoly.eval X f =
      slope octic1027 ^ 2 * QPoly.eval X P2.U * halfW octic1027 wLinear1027 wConstant1027 ^ 2 :=
  half1027_at_root (slope octic1027) X (slope_root octic1027)

end Seven.Mumford
