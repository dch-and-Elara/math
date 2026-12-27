import Tower.ActualSites

namespace Seven.Tower.Jacobian
open Seven.Tower.Norm Seven.Tower.RationalSites Primes.Data Seven.Characters
noncomputable section
namespace Quot
variable {n : ℕ} (Q : Quot n)


lemma local_project (x : Q.W.cycles) (v : Place) (i : Cube n) :
    ∃ t : geometric.L v, ∀ g : Q.trivialAt v, geometric.embed v
        (geometric.act (Q.lift i)⁻¹ (x.val (Q.shifted v i g).val 0)) =
      geometric.localAct v g.val t - t := by
  obtain ⟨b,hb⟩ := x.property.2.2.1 v
  let u := geometric.act (Q.lift i)⁻¹ (x.val (Q.lift i) 0)
  refine ⟨b i - geometric.embed v u, fun g => ?_⟩
  have he : (Q.shifted v i g).val * Q.lift i = Q.lift i * ResV v g.val := by
    simp [shifted]
  have hv := congrFun (hb g.val) i
  change geometric.embed v (x.val (ResV v g.val) (i+0)) =
    geometric.localAct v g.val (b (i + Q.π (ResV v g.val))) - b i at hv
  rw [add_zero,g.property,add_zero] at hv
  rw [Q.projected x _ _ _ he,map_sub,hv,map_sub,map_sub]
  have hc : geometric.embed v (geometric.act (ResV v g.val) u) =
      geometric.localAct v g.val (geometric.embed v u) := embed_equivariant v g.val u
  rw [hc]
  abel

def ev (x : Q.W.cycles) : Q.H → geometric.M := fun g => x.val g.val 0

lemma ev_boundary (x : Q.W.cycles) (a : Cube n → geometric.M) (d : ℕ)
    (h : Q.W.boundary a = d • x.val) :
    Q.onField.boundary (a 0) = d • Q.ev x := by
  funext g
  have e := congrFun (congrFun h (g : Q.H).val) 0
  change geometric.act g.val (a (0+Q.π g.val)) - a 0 = d • x.val g.val 0 at e
  rw [show Q.π g.val = 0 from g.property,zero_add] at e
  exact e

def restrictCycles : Q.W.cycles →+ Q.onField.cycles where
  toFun x := ⟨Q.ev x,by
    obtain ⟨hx,_,_,k,a,ha⟩ := x.property
    refine ⟨?_,?_,fun u => Q.local_project x u.1 u.2,k,a 0,Q.ev_boundary x a _ ha⟩
    · exact (hx.comp (fun t => t 0)).comp_continuous (continuous_subtypeVal (p:= (· ∈ Q.H)))
    · intro g h
      have hh := Q.crossed x (g : Q.H).val (h : Q.H).val 0
      rw [show Q.π g.val = 0 from g.property,zero_add] at hh
      exact hh⟩
  map_add' _ _ := rfl
  map_zero' := rfl

lemma respects : Q.W.principal ≤ Q.onField.principal.comap Q.restrictCycles := by
  rintro x ⟨a,ha⟩
  refine ⟨a 0,?_⟩
  have h := Q.ev_boundary x a 1 (by rw [one_smul]; exact ha)
  rw [one_smul] at h
  exact h

def restrictClasses : Q.W.Classes →+ Q.onField.Classes :=
  QuotientAddGroup.map _ _ Q.restrictCycles Q.respects

end Quot
end
#print axioms Quot.restrictClasses
end Seven.Tower.Jacobian
