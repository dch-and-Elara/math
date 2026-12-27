import Tower.LocalRestriction
import Tower.EtaleEvaluation

namespace Seven.Tower.Ambient
open Seven.Descent Seven.Descent.Global Seven.Tower.RationalSites
noncomputable section

variable {C : Norm.Coeff rational} (h : Compatible C) (a : Side) (d : ℤ)

/-- Odd degree descent, in the quartic coordinate of the étale algebra.
The local and global connecting maps are fixed continuous-cochain constructions. -/
structure Etale where
  e : H C ≃+ Additive (Sq (K a))
  ev : ∀ v, Coordinate C a v
  natural : ∀ v x, ev v (localH (place v.val) h x) =
    Additive.ofMul (localize a v.val.val (e x).toMul)
  branch : ∃ w, e (connect C w) = Additive.ofMul (cl (-(d : K a)*theta a))
  affine : ∀ v, Evaluation (ev v) d
  size : ∀ v : RecordedPlace, (twice (LocalPts C (place v.val))).range.index =
    2^localDim a v.val.val
  good : ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    ((monicQuintic a d).map (Int.castRingHom (ZMod p))).Separable →
    ∀ x, loc h ⟨p,.inr hp⟩ (forgetTwo C x) = 0 ↔ Unramified p (e x).toMul

namespace Etale
variable {h a d}

theorem branchAt (A : Etale h a d) (v : RecordedPlace) :
    Evaluates (A.ev v) (-(d : K a)*theta a) := by
  obtain ⟨w,hw⟩ := A.branch
  have hz : forgetTwo C (connect C w) = 0 :=
    AddMonoidHom.mem_ker.mp (by rw [← middle]; exact ⟨w,rfl⟩)
  have hξ : localH (place v.val) h (connect C w) ∈ (forgetLocal C (place v.val)).ker :=
    AddMonoidHom.mem_ker.mpr (by rw [local_square,hz,map_zero])
  rw [← local_middle] at hξ
  obtain ⟨P,hP⟩ := hξ
  exact ⟨P,by rw [hP,A.natural,hw];rfl⟩

def diagram (r : Run) (hd : r.twist ≠ 0) (A : Etale h r.side r.twist) :
    KummerDiagram (loc h) (forgetTwo C) r where
  rootKernel := (A.e.toEquiv.trans Additive.toMul).trans (project r.side).symm
  atPlace v := localChart v (A.ev v) (A.size v)
  restrict v := localH (place v.val) h
  natural v := local_square h v.val
  squareclass := A.natural
  good := A.good
  evaluation v w := (A.affine v).witness hd (A.branchAt v) w

theorem projects (r : Run) (hd : r.twist ≠ 0) (A : Etale h r.side r.twist) (x : H C) :
    toClass (A.diagram r hd).descent x = (A.e x).toMul := rfl

end Etale
end
#print axioms Etale.diagram
end Seven.Tower.Ambient
