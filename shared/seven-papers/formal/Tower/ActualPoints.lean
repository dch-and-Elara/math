import Tower.SplittingGroup

namespace Seven.Tower.Jacobian
open Seven.Tower.Norm Seven.Tower.RationalSites Primes.Data Seven.Characters
noncomputable section
namespace Quot
variable {n : ℕ} (Q : Quot n)


abbrev induced := geometric.weil Q.π
abbrev fixedPts := ↥(Coeff.fixedPoints (fun g : Q.H => geometric.act g.val))
abbrev fixedAll := ↥(Coeff.fixedPoints Q.induced.act)

lemma fixed_all (x : Q.fixedAll) (g : Absolute) (i : Cube n) :
    geometric.act g (x.val (i+Q.π g)) = x.val i := congrFun (x.property g) i

def eval : Q.fixedAll →+ Q.fixedPts where
  toFun x := ⟨x.val 0,fun g => by
    have h := Q.fixed_all x g.val 0
    rw [show Q.π g.val = 0 from g.property,zero_add] at h
    exact h⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def sectionPt (p : Q.fixedPts) : Q.fixedAll :=
  ⟨fun i => geometric.act (Q.lift i)⁻¹ p.val,fun g => by
    funext i
    change geometric.act g (geometric.act (Q.lift (i+Q.π g))⁻¹ p.val) = _
    have h : geometric.act (Q.link i g).val p.val = p.val := p.property _
    simp only [link,action] at h
    exact (cancel (Q.lift i) _).symm.trans (congrArg (geometric.act (Q.lift i)⁻¹) h)⟩

def pointsEquiv : Q.fixedAll ≃+ Q.fixedPts where
  toFun := Q.eval
  invFun := Q.sectionPt
  map_add' := Q.eval.map_add
  left_inv x := by
    apply Subtype.ext
    funext i
    change geometric.act (Q.lift i)⁻¹ (x.val 0) = x.val i
    have h := Q.fixed_all x (Q.lift i) 0
    rw [Q.proj,zero_add] at h
    rw [← h,cancel]
  right_inv p := by
    apply Subtype.ext
    change geometric.act (Q.lift 0)⁻¹ p.val = p.val
    rw [lift_zero,inv_one,action_one]

end Quot

def rationalOver (E : IntermediateField ℚ L) :=
  Coeff.fixedPoints (fun g : E.fixingSubgroup => geometric.act g.val)

def rationalEquiv (F : Primes.Data) (m : ℕ) (avoid : ¬ F.good 85121) :
    points F geometric (m+2) 1 ≃+ ↥(rationalOver (F.K (m+2))) := by
  change ↥(Coeff.fixedPoints ((twisted geometric 1).weil (signature F (m+2))).act) ≃+ _
  rw [twisted_one]
  unfold rationalOver
  rw [← fixed F _ avoid]
  exact (coords F _ avoid).pointsEquiv

end
#print axioms rationalEquiv
end Seven.Tower.Jacobian
