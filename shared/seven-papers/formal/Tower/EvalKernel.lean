import Tower.RestrictCycles
import Tower.Coinduction

namespace Seven.Tower.Jacobian
open Seven.Tower.Norm Seven.Tower.RationalSites Primes.Data Seven.Characters
noncomputable section
namespace Quot
variable {n : ℕ} (Q : Quot n)

lemma kernel (x : Q.W.cycles) (a : geometric.M) (ha : Q.onField.boundary a = Q.ev x) :
    x.val ∈ Q.W.boundary.range := by
  let b (i : Cube n) := a + x.val (Q.lift i) 0
  refine ⟨fun i => geometric.act (Q.lift i)⁻¹ (b i),?_⟩
  funext g i
  change geometric.act g (geometric.act (Q.lift (i+Q.π g))⁻¹ (b (i+Q.π g))) -
    geometric.act (Q.lift i)⁻¹ (b i) = x.val g i
  rw [← Q.cancel_link,← map_sub]
  have eq : (Q.link i g).val * Q.lift (i+Q.π g) = Q.lift i * g := by simp [link]
  have h := Q.crossed x (Q.link i g).val (Q.lift (i+Q.π g)) 0
  have he : geometric.act (Q.link i g).val a - a = x.val (Q.link i g).val 0 :=
    congrFun ha (Q.link i g)
  rw [eq,Q.crossed,Q.proj,zero_add,show Q.π (Q.link i g).val = 0 from (Q.link i g).property,
    zero_add,← he] at h
  have hz : geometric.act (Q.link i g).val (b (i+Q.π g)) - b i =
      geometric.act (Q.lift i) (x.val g i) := by
    unfold b
    rw [map_add]
    have e := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
    rw [e]
    abel
  rw [hz,cancel]

theorem injection : Function.Injective Q.restrictClasses := by
  have ker (t : Q.W.Classes) (h : Q.restrictClasses t = 0) : t = 0 := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective Q.W.principal t
    have hf : Q.restrictCycles x ∈ Q.onField.principal :=
      (QuotientAddGroup.eq_zero_iff _).mp h
    obtain ⟨a,ha⟩ := hf
    exact (QuotientAddGroup.eq_zero_iff _).mpr (Q.kernel x a ha)
  intro a b h
  exact sub_eq_zero.mp (ker (a-b) (by rw [map_sub,h,sub_self]))

end Quot
end
#print axioms Quot.injection
end Seven.Tower.Jacobian
