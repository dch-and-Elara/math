import Descent.GlobalTwoSquare

namespace Seven.Descent.Global

open NumberField Seven.Mumford
noncomputable section

namespace Dya

variable {a : Side}

def t : (a : Side) → O a
  | .J => z .J
  | .B => elem .B (-1) (-1) 2 1

theorem t_eval (a : Side) : QPoly.eval (root a) a.dyadicGenerator = (t a : K a) := by
  cases a <;> decide +kernel

theorem pi_eval (a : Side) : QPoly.eval (root a) a.dyadicUniformizer = (pi a : K a) := by
  cases a <;> decide +kernel

def basisU : (a : Side) → List (O a)
  | .J => [t .J, 1+t .J, 2+t .J, 3+t .J, 4+t .J]
  | .B => [t .B, 1+t .B, 3+t .B, 4+t .B, 1+2*t .B]

def runBits {M : Type*} [CommMonoid M] : List M → ℕ → M
  | [],_ => 1
  | x::xs,n => (if n%2 = 1 then x else 1) * runBits xs (n/2)

def unit (a : Side) := runBits (basisU a)

def coords (x : K a) : V := (x.re.re.num,x.re.im.num,x.im.re.num,x.im.im.num)
def unitTest (a : Side) (x : O a) :=
  decide (¬(2 : ℤ) ∣ ((x : K a).norm.norm).num)

theorem unit_sound {x : O a} (h : unitTest a x = true) : x ∉ ideal (pi a) := by
  apply test_nonzero (p := 2) (by rw [pi_norm]; decide)
  refine List.any_eq_true.mpr ⟨0,by decide,?_⟩
  simpa [unitTest] using h

def testU (a : Side) (n : ℕ) :=
  let u := unit a n
  let v := coords (u : K a)
  unitTest a u &&
    decide ((val a v : K a) = (u : K a) ∧ (n = 0 ∨ code v ∉ squares a))

def y (a : Side) (c : DyadicValue) := QPoly.eval (t a : K a) c.unitCoeffs

def checkV (a : Side) (c : DyadicValue) :=
  let u := unit a c.unitBits
  let v := coords (y a c * (u : K a))
  unitTest a (val a v) &&
    decide (c.unitBits < 32 ∧ (val a v : K a) = y a c * (u : K a) ∧ code v ∈ squares a)

def checkRow (c : DyadicArchive.CheckedRow) :=
  (c.certificate.witnessValues ++ c.certificate.generatorValues).all (checkV c.run.side)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem testU_all (a : Side) : (List.range 32).all (testU a) = true := by
  cases a <;> decide +kernel

end Dya

end
end Seven.Descent.Global
