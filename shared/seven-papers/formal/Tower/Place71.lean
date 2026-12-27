import Tower.Dyadic
import Tower.Richelot
import Mathlib.Tactic.FinCases

namespace Seven.Tower.Seed.P71
open Seven.Richelot

variable {K : Type} [Field K] [CharZero K]

def h (x : K) := x^3-64*x^2/25-21387*x/125+2142/125
def g (x : K) := x^4+461*x^3/25-173989*x^2/125+6074079*x/625+509796/625
def up (x : K) := x^2-114*x/25+9/25
def uq (x : K) := x^2-22*x-11

theorem graph (x : K) : (h x)^2 + 19 * neighbor x = up x * g x := by
  unfold h g up neighbor
  ring

theorem reduction (x : K) :
    h x + 304*x = (x+486/25)*uq x + (71448*x+28872)/125 := by
  unfold h uq
  ring

theorem norm (x y : K) (tr : x+y=22) (pr : x*y = -11) :
    (71448*x+28872)/125 * ((71448*y+28872)/125) = -9936764928/15625 := by
  linear_combination (71448*28872/15625)*tr + (71448^2/15625)*pr

theorem norm_unit : (-9936764928 : ZMod 71) ≠ 0 ∧ (15625 : ZMod 71) ≠ 0 := by decide

def left (x : ZMod 71) := x^2+9*x+7
def right (x : ZMod 71) := x^2+35*x-19
theorem factors (x : ZMod 71) :
    625*x^4+11525*x^3-869945*x^2+6074079*x+509796 = 625 * left x * right x := by
  have eq : (71 : ZMod 71) = 0 := by decide
  unfold left right
  linear_combination (-225*x^3-14920*x^2+84899*x+8351) * eq

set_option maxHeartbeats 2000000 in
theorem no_roots (x : ZMod 71) : left x ≠ 0 ∧ right x ≠ 0 := by
  fin_cases x <;> decide

theorem distinct : left ≠ right := by
  intro he
  exact (by decide : left 0 ≠ right 0) (congrFun he 0)

end Seven.Tower.Seed.P71
