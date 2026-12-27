import Tower.EtaleDiagram
import Tower.CTCharacters
import Tower.KummerDual
import Tower.NeighborCross

namespace Seven.Tower.Curves
open Seven.Descent Seven.Descent.Global Seven.Tower.Ambient Seven.Tower.Primes
noncomputable section
variable {D : Data} {u v : Bool}

lemma seedSideJ (u v : Bool) : (Norm.oldJ u v).side = .J := by
  cases u <;> cases v <;> rfl
lemma seedSideB (u v : Bool) : (Norm.oldB u v).side = .B := by
  cases u <;> cases v <;> rfl

def seedDiagram {a : Side} {C : Norm.Coeff RationalSites.rational} {h : Compatible C}
    {r : Run} (hs : r.side = a) (hd : r.twist ≠ 0) (E : Etale h a r.twist) :
    KummerDiagram (loc h) (forgetTwo C) r := by
  subst a
  exact E.diagram r hd

structure SeedModel (D : Data) (u v : Bool) where
  I : Input (scalar D u v)
  j : Etale (twisted_compatible (scalar D u v)) .J (Norm.oldJ u v).twist
  b : Etale (RicNeighbor.twisted_compatible (scalar D u v)) .B (Norm.oldB u v).twist

namespace SeedModel
variable (S : SeedModel D u v)

def old : Old D u v where
  I := S.I
  Jmap := seedDiagram (seedSideJ u v) (by cases u <;> cases v <;> decide +kernel) S.j
  Bmap := seedDiagram (seedSideB u v) (by cases u <;> cases v <;> decide +kernel) S.b

theorem chart (h : (u || v) = true) (x : H (right (scalar D u v))) :
    (S.b.e x).toMul = toClass (S.old.bChart h) x := by
  cases u <;> cases v <;> first | contradiction | rfl

theorem point : ∃ x, S.j.e (connect _ x) =
    Additive.ofMul (cl (Dual.point (-scalar D u v))) := by
  obtain ⟨w,hw⟩ := S.j.branch
  have e : Dual.point (-scalar D u v) =
      -((Norm.oldJ u v).twist : K .J)*theta .J := by
    rw [Dual.point,(seed_eq D u v).1,map_neg,map_intCast]
  exact ⟨w,hw.trans (congrArg (fun t => Additive.ofMul (cl t)) e.symm)⟩

structure Polarized where
  phi : Input.BranchMap S.I
  left_chart : phi.j = S.j.e
  right_chart : phi.b = S.b.e
  q : Seven.Tower.CT.Form (Old.fromJ D u v)
  p : Seven.Tower.CT.Form (Old.fromB D u v)
  adj : ∀ y x, p.b y (S.I.dual.f.push x) = q.b (S.I.dual.g.push y) x

def compatibility (h : (u || v) = true) (P : Polarized S) : S.old.Compatibility h where
  M := P.phi.maps S.I
  branch := by
    obtain ⟨w,hw⟩ := S.point
    refine ⟨w,?_⟩
    change P.phi.j (connect _ w) = _
    rw [P.left_chart]
    exact hw
  chart := by
    intro x
    change (P.phi.b x).toMul = _
    rw [P.right_chart]
    exact S.chart h x
  q := P.q.b
  p := P.p.b
  sep := P.q.nd
  alt := P.p.alt
  adj := P.adj

end SeedModel
end
#print axioms SeedModel.compatibility
end Seven.Tower.Curves
