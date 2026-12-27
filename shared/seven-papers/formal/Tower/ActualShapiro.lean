import Tower.EvalKernel
import Tower.OrbitGluing

namespace Seven.Tower.Jacobian
open Seven.Tower.Norm Seven.Tower.RationalSites Primes.Data Seven.Characters
noncomputable section
namespace Quot
variable {n : ℕ} (Q : Quot n)

lemma local_law (v : Place) (g h : rational.Gv v) (x : geometric.L v) :
    geometric.localAct v (g*h) x = geometric.localAct v g (geometric.localAct v h x) :=
  (comp (gal v h).toRingEquiv.toRingHom (gal v g).toRingEquiv.toRingHom x).symm

lemma coind_local (z : Q.onField.cycles) (v : Place) :
    ∃ t : Q.W.L v, ∀ g, Q.W.embed v (Q.coind z (rational.res v g)) =
      Q.W.localAct v g t - t := by
  let f := fun g i => geometric.embed v (Q.coind z (ResV v g) i)
  let π := fun g => Q.π (ResV v g)
  have mul (g h : rational.Gv v) : ResV v (g*h) = ResV v g * ResV v h :=
    (localMap v).map_mul g h
  have hm (g h) : π (g*h) = π g + π h := by unfold π; rw [mul,Q.mul]
  have hcross (g h i) : f (g*h) i = f g i + geometric.localAct v g (f h (i+π g)) := by
    unfold f
    rw [mul,Q.coind_crossed,map_add]
    exact congrArg (_ + ·) (embed_equivariant v g _)
  have hz (i) : ∃ x, ∀ g, π g = 0 → f g i = geometric.localAct v g x - x := by
    obtain ⟨a,ha⟩ := z.property.2.2.1 (v,i)
    refine ⟨a,fun g hg => ?_⟩
    have e : Q.link i (ResV v g) = Q.shifted v i ⟨g,hg⟩ := by
      apply Subtype.ext
      simp only [link,shifted,show Q.π (ResV v g) = 0 from hg,add_zero]
    unfold f coind
    rw [e]
    exact ha ⟨g,hg⟩
  obtain ⟨x,hx⟩ := OrbitGluing.glue π hm (geometric.localAct v) (local_law v) f hcross hz
  refine ⟨x,fun g => ?_⟩
  funext i
  change f g (i+0) = _
  rw [add_zero]
  exact hx g i

def modelCycle (z : Q.onField.cycles) : Q.W.cycles :=
  ⟨Q.coind z,Q.coind_lc z,fun g h => funext (Q.coind_crossed z g h),
    Q.coind_local z,Q.coind_primary z⟩

theorem surjection : Function.Surjective Q.restrictClasses := by
  intro y
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective Q.onField.principal y
  refine ⟨Q.W.cls (Q.modelCycle z),?_⟩
  change Q.onField.cls (Q.restrictCycles (Q.modelCycle z)) = Q.onField.cls z
  apply congrArg
  apply Subtype.ext
  funext g
  change geometric.act (Q.lift 0)⁻¹ (z.val (Q.link 0 g.val)) = z.val g
  rw [Q.at_zero,Q.lift_zero,inv_one,action_one]

def shapiro : Q.W.Classes ≃+ Q.onField.Classes :=
  AddEquiv.ofBijective Q.restrictClasses ⟨Q.injection,Q.surjection⟩

end Quot
end
#print axioms Quot.shapiro
end Seven.Tower.Jacobian
