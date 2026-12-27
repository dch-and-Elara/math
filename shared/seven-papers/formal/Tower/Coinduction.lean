import Tower.ActualSites

namespace Seven.Tower.Jacobian
open Seven.Tower.Norm Seven.Tower.RationalSites Primes.Data Seven.Characters
noncomputable section
namespace Quot
variable {n : ℕ} (Q : Quot n)

open Filter Topology

def coind (z : Q.onField.cycles) (g : Absolute) (i : Cube n) : geometric.M :=
  geometric.act (Q.lift i)⁻¹ (z.val (Q.link i g))

lemma continuous_link (i : Cube n) : Continuous (Q.link i) := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul continuous_id).mul
    ((Q.lc.comp fun k => (Q.lift (i+k))⁻¹).continuous)

lemma coind_lc (z : Q.onField.cycles) : IsLocallyConstant (Q.coind z) := by
  have h (i : Cube n) : IsLocallyConstant fun g => Q.coind z g i :=
    ((show IsLocallyConstant (z.val : Q.H → geometric.M) from z.property.1).comp_continuous
      (Q.continuous_link i)).comp (geometric.act (Q.lift i)⁻¹)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hev := (Filter.eventually_all.mpr fun i => (h i).eventually_eq g)
  exact hev.mono fun _ h' => funext h'

lemma cancel_link (i : Cube n) (g : Absolute) (x : geometric.M) :
    geometric.act (Q.lift i)⁻¹ (geometric.act (Q.link i g).val x) =
      geometric.act g (geometric.act (Q.lift (i+Q.π g))⁻¹ x) := by
  simp only [link,action]
  exact cancel _ _

lemma coind_crossed (z : Q.onField.cycles) (g h : Absolute) (i : Cube n) :
    Q.coind z (g*h) i = Q.coind z g i + geometric.act g (Q.coind z h (i+Q.π g)) := by
  have eq : z.val (Q.link i g * Q.link (i+Q.π g) h) =
      z.val (Q.link i g) + geometric.act (Q.link i g).val (z.val (Q.link (i+Q.π g) h)) :=
    z.property.2.1 _ _
  unfold coind
  rw [Q.chain,eq,map_add,Q.cancel_link]

lemma coind_primary (z : Q.onField.cycles) :
    ∃ k : ℕ, (2^k : ℕ) • Q.coind z ∈ Q.W.boundary.range := by
  obtain ⟨k,a,ha⟩ := z.property.2.2.2
  refine ⟨k,fun i => geometric.act (Q.lift i)⁻¹ a,?_⟩
  funext g i
  have e : geometric.act (Q.link i g).val a - a = (2^k:ℕ) • z.val (Q.link i g) :=
    congrFun ha (Q.link i g)
  change geometric.act g (geometric.act (Q.lift (i+Q.π g))⁻¹ a) - geometric.act (Q.lift i)⁻¹ a =
     (2^k:ℕ) • geometric.act (Q.lift i)⁻¹ (z.val (Q.link i g))
  rw [← Q.cancel_link,← map_sub,e,map_nsmul]

end Quot
end
#print axioms Quot.coind_lc
#print axioms Quot.coind_primary
end Seven.Tower.Jacobian
