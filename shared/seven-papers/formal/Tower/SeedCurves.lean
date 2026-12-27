import Tower.DoubleHom
import Tower.JacobianTower
import Tower.DualTransfer
import Tower.PacketBridge

namespace Seven.Tower.Curves
open Seven.Descent Seven.Descent.Global Seven.Tower.Ambient Seven.Tower.Primes
noncomputable section
variable (D : Data) (u v : Bool)
abbrev scalar := Norm.baseTwist D ∅ u v

lemma seed_eq : scalar D u v = (Norm.oldJ u v).twist ∧
    scalar D u v = (Norm.oldB u v).twist := by
  rw [scalar,Norm.twist_eq,Finset.prod_empty,mul_one]
  cases u <;> cases v <;> exact ⟨rfl,rfl⟩

/-- Separate the Kummer diagrams of the two actual Jacobians from the
comparison of their geometric branch modules. -/
structure Old where
  I : Input (scalar D u v)
  Jmap : KummerDiagram I.j.loc I.j.δ (Norm.oldJ u v)
  Bmap : KummerDiagram I.b.loc I.b.δ (Norm.oldB u v)

variable {D u v}
namespace Old
variable (R : Old D u v)

def CrossData : Prop :=
  let s := Dual.initial u v
  let A := (left (scalar D u v)).Classes
  let B := (right (scalar D u v)).Classes
  ∃ (M : Dual.SequenceMap R.I.j R.I.b R.I.dual.g.push)
      (P : Type) (_ : AddCommGroup P)
      (C : Plane.Cross B P) (q : A →+ A →+ P),
    Dual.push R.I.j M.j (Additive.ofMul (cl (Dual.point (-s.twist)))) = 0 ∧
    Dual.inc R.I.b C.x = R.I.b.δ (M.b.symm (Additive.ofMul (cl (Dual.label s.left)))) ∧
    Dual.inc R.I.b C.y = R.I.b.δ (M.b.symm (Additive.ofMul (cl (Dual.label s.right)))) ∧
    (Finite A → ∀ x, (∀ y, q x y = 0) → x = 0) ∧
    (∀ y x, C.pair y (R.I.dual.f.push x) = q (R.I.dual.g.push y) x)

theorem descent (h : (u || v) = true → R.CrossData) :
    Module.Finite ℤ (Jacobian.J D 0 (scalar D u v)) ∧
    Norm.Descent (Jacobian.Sh D 0 (scalar D u v)) ∅ u v
      (Module.finrank ℤ (Jacobian.J D 0 (scalar D u v))) :=
  ⟨R.I.fgJ,Dual.descent R.I.j R.I.b u v R.Jmap.descent R.Bmap.descent
    R.I.dual.f.push R.I.dual.g.push R.I.composites h⟩

end Old
end
#print axioms Old.descent
end Seven.Tower.Curves
