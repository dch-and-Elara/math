import Tower.ActualShapiro

namespace Seven.Tower.Jacobian
open Seven.Tower.Norm Seven.Tower.RationalSites Primes.Data Seven.Characters
noncomputable section
namespace Quot
variable {n : ℕ} (Q : Quot n)


variable {e : ℕ} (π : Cube n →+ Cube e) (sur : Function.Surjective (π ∘ Q.π))

def smaller (sur : Function.Surjective (π ∘ Q.π)) : Quot e where
  π := π ∘ Q.π
  mul := fun g h => by simp [Q.mul]
  lc := Q.lc.comp π
  onto := sur

def inclusion (g : Q.H) : (Q.smaller π sur).H :=
  ⟨g.val,show π (Q.π g.val) = 0 by rw [show Q.π g.val = 0 from g.property,map_zero]⟩

def restriction : (Q.smaller π sur).onField.Classes →+ Q.onField.Classes :=
  Q.shapiro.toAddMonoidHom.comp
    ((geometric.inflate Q.π π).push.comp (Q.smaller π sur).shapiro.symm.toAddMonoidHom)

theorem restrict_cocycle (x : (Q.smaller π sur).onField.cycles) :
    ∃ y : Q.onField.cycles, (∀ g, y.val g = x.val (Q.inclusion π sur g)) ∧
      Q.restriction π sur ((Q.smaller π sur).onField.cls x) = Q.onField.cls y := by
  let B := Q.smaller π sur
  let z := B.modelCycle x
  let w := (geometric.inflate Q.π π).onCycles z
  refine ⟨Q.restrictCycles w,?_,?_⟩
  · intro g
    change B.coind x g.val (π 0) = x.val (Q.inclusion π sur g)
    rw [map_zero]
    change geometric.act (B.lift 0)⁻¹ (x.val (B.link 0 (Q.inclusion π sur g).val)) = _
    rw [B.at_zero,B.lift_zero,inv_one,action_one]
  · have h : B.shapiro (B.W.cls z) = B.onField.cls x := by
      change B.onField.cls (B.restrictCycles z) = _
      apply congrArg
      apply Subtype.ext
      funext g
      change geometric.act (B.lift 0)⁻¹ (x.val (B.link 0 g.val)) = x.val g
      rw [B.at_zero,B.lift_zero,inv_one,action_one]
    change Q.shapiro ((geometric.inflate Q.π π).push (B.shapiro.symm (B.onField.cls x))) = _
    rw [← h,AddEquiv.symm_apply_apply]
    rfl

abbrev Small := Σ i : Coeff.Quotients n, PLift (Function.Surjective (i.2 ∘ Q.π))

def properImages : AddSubgroup Q.onField.Classes :=
  ⨆ i : Q.Small, (Q.restriction i.1.2 i.2.down).range

lemma outside (x : Q.W.Classes) (h : x ∉ geometric.old Q.π) :
    Q.shapiro x ∉ Q.properImages := by
  have le : Q.properImages ≤ (geometric.old Q.π).comap Q.shapiro.symm.toAddMonoidHom := by
    apply iSup_le
    intro i y hy
    obtain ⟨t,rfl⟩ := hy
    apply (show (geometric.inflate Q.π i.1.2).push.range ≤ geometric.old Q.π from
      le_iSup (fun j : Coeff.Quotients n => (geometric.inflate Q.π j.2).push.range) i.1)
    exact ⟨(Q.smaller i.1.2 i.2.down).shapiro.symm t,
      (Q.shapiro.symm_apply_apply _).symm⟩
  intro hx
  have hn : Q.shapiro.symm (Q.shapiro x) ∈ geometric.old Q.π := le hx
  exact h (by simpa using hn)

end Quot
end
#print axioms Quot.restrict_cocycle
#print axioms Quot.outside
end Seven.Tower.Jacobian
