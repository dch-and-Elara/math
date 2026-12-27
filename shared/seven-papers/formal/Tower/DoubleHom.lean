import Tower.RationalTorsion
import Tower.NeighborPoints

namespace Seven.Tower.Ambient
open Seven.Descent Seven.Tower.Norm Seven.Tower.RationalSites
noncomputable section

lemma rank_le {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] [Module.Finite ℤ B]
    (f : A →+ B) (g : B →+ A) (h : ∀ x, g (f x) = (2:ℕ) • x) :
    Module.finrank ℤ A ≤ Module.finrank ℤ B := by
  let l := f.toIntLinearMap
  have t : l.ker ≤ Submodule.torsion ℤ A := by
    intro x hx
    refine ⟨⟨2,mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩,?_⟩
    change (2:ℤ) • x = 0
    simpa only [two_zsmul,two_smul] using
      (show (2:ℕ) • x = 0 by rw [← h,show f x = 0 from hx,map_zero])
  rw [← finrank_quotient_eq_of_le_torsion t,l.quotKerEquivRange.finrank_eq]
  exact Submodule.finrank_le _

variable {C D : Coeff rational}

lemma sha_double (f : C.Hom D) (g : D.Hom C)
    (h : ∀ x, g.f (f.f x) = (2:ℕ) • x) (x : C.Classes) :
    g.push (f.push x) = (2:ℕ) • x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective C.principal x
  change C.cls (g.onCycles (f.onCycles z)) = (2:ℕ) • C.cls z
  rw [← map_nsmul]
  exact congrArg C.cls (Subtype.ext (funext fun σ => h (z.val σ)))

structure Duality (C D : Coeff rational) where
  f : C.Hom D
  g : D.Hom C
  gf : ∀ x, g.f (f.f x) = (2:ℕ) • x
  fg : ∀ x, f.f (g.f x) = (2:ℕ) • x

theorem Duality.rank [Module.Finite ℤ (Points C)] [Module.Finite ℤ (Points D)]
    (P : Duality C D) :
    Module.finrank ℤ (Points C) = Module.finrank ℤ (Points D) :=
  le_antisymm (rank_le P.f.fixed P.g.fixed (fun x => Subtype.ext (P.gf x.val)))
    (rank_le P.g.fixed P.f.fixed (fun x => Subtype.ext (P.fg x.val)))

abbrev left (d : ℚ) := twisted Jacobian.geometric d
abbrev right (d : ℚ) := twisted RicNeighbor.geometric d

structure Input (d : ℚ) where
  nonzero : d ≠ 0
  dual : Duality (left d) (right d)
  [fgJ : Module.Finite ℤ (Points (left d))]
  [fgB : Module.Finite ℤ (Points (right d))]
  jbits : BranchBits .J d (Points (left d))
  bbits : BranchBits .B d (Points (right d))



namespace Input
variable {d : ℚ} (I : Input d)
def j : RationalExact (left d).Classes (Module.finrank ℤ (Points (left d))) :=
  let _ := I.fgJ
  exactTwist (twisted_compatible d) I.jbits I.nonzero

def b : RationalExact (right d).Classes (Module.finrank ℤ (Points (left d))) :=
  let _ := I.fgJ
  let _ := I.fgB
  let M := exactTwist (RicNeighbor.twisted_compatible d) I.bbits I.nonzero
  { M with e := by rw [I.dual.rank];exact M.e }

theorem composites (x : (left d).Classes) :
    I.dual.g.push (I.dual.f.push x) = (2:ℕ) • x :=
  sha_double I.dual.f I.dual.g I.dual.gf x

end Input
end
#print axioms Input.composites
#print axioms Input.b
end Seven.Tower.Ambient
