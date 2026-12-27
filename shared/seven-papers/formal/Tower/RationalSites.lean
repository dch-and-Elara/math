import Tower.Absolute
import Tower.Cohomological
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Basic.Real.Basic

namespace Seven.Tower.RationalSites
open Seven.Tower.Primes.Data Seven.Tower.Norm
noncomputable section

abbrev Place := Option Nat.Primes

def completion : Place → Type
  | none => ℝ
  | some p => @Padic p.val ⟨p.property⟩

instance completionField (v : Place) : Field (completion v) := by
  cases v with
  | none => exact (inferInstance : Field ℝ)
  | some p =>
    let _ : Fact (Nat.Prime p.val) := ⟨p.property⟩
    exact (inferInstance : Field ℚ_[p.val])

instance completionCharZero (v : Place) : CharZero (completion v) := by
  cases v with
  | none => exact (inferInstance : CharZero ℝ)
  | some p =>
    let _ : Fact (Nat.Prime p.val) := ⟨p.property⟩
    exact (inferInstance : CharZero ℚ_[p.val])

def localMap (v : Place) :
    Field.absoluteGaloisGroup (completion v) →ₜ* Field.absoluteGaloisGroup ℚ :=
  Field.absoluteGaloisGroup.map (algebraMap ℚ (completion v))

/-- One real completion and exactly one p-adic completion for every prime p.
Global and local Galois groups have the Krull topology. -/
abbrev rational : Sites where
  G := Absolute
  group := inferInstance
  top := inferInstance
  V := Place
  Gv v := Field.absoluteGaloisGroup (completion v)
  res v := localMap v

variable (F : Primes.Data) (n : ℕ)

def signature : rational.G → Seven.Characters.Cube n := F.rho n

theorem locally_constant : IsLocallyConstant (signature F n) := F.rho_lc n

theorem quadratic_character (a : Seven.Characters.Cube n) (σ : Absolute) :
    σ (F.generator a).val = (Seven.Characters.entry a (signature F n σ) : L) *
      (F.generator a).val := F.rho_equation n σ a

end
#print axioms locally_constant
#print axioms quadratic_character
end Seven.Tower.RationalSites
