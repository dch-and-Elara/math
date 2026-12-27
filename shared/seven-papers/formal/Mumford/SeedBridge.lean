import Mumford.Scalars
import Tower.Seed
import Mathlib.Tactic.NormNum

namespace Seven.Mumford

set_option maxRecDepth 8192

/-- The first rational octic is the same integral polynomial used in the Tower seeds. -/
theorem octic19_tower (x : ℤ) :
    QPoly.eval (x : ℚ) octic19 = (Seven.Tower.Seed.octic x : ℚ) := by
  norm_num [octic19, QPoly.eval, Seven.Tower.Seed.octic]
  ring

/-- The reconstructed coefficient vector has the numerator and denominator checked by Tower.Seed. -/
theorem scalarC19_tower (x : ℤ) :
    (Seven.Tower.Seed.denC : ℚ) * QPoly.eval (x : ℚ) scalarC19 =
      (Seven.Tower.Seed.numC x : ℚ) := by
  norm_num [scalarC19, QPoly.eval, Seven.Tower.Seed.denC, Seven.Tower.Seed.numC]
  ring

theorem scalarL_tower (x : ℤ) :
    (Seven.Tower.Seed.denL : ℚ) * QPoly.eval (x : ℚ) scalarL =
      (Seven.Tower.Seed.numL x : ℚ) := by
  norm_num [scalarL, QPoly.eval, Seven.Tower.Seed.denL, Seven.Tower.Seed.numL]
  ring

theorem scalarC19_tower_div (x : ℤ) :
    QPoly.eval (x : ℚ) scalarC19 =
      (Seven.Tower.Seed.numC x : ℚ) / (Seven.Tower.Seed.denC : ℚ) := by
  refine (eq_div_iff (by norm_num [Seven.Tower.Seed.denC])).2 ?_
  rw [mul_comm, scalarC19_tower]

theorem scalarL_tower_div (x : ℤ) :
    QPoly.eval (x : ℚ) scalarL =
      (Seven.Tower.Seed.numL x : ℚ) / (Seven.Tower.Seed.denL : ℚ) := by
  refine (eq_div_iff (by norm_num [Seven.Tower.Seed.denL])).2 ?_
  rw [mul_comm, scalarL_tower]

end Seven.Mumford
