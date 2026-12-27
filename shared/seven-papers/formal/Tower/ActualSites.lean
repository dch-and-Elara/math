import Tower.SplittingGroup

namespace Seven.Tower.Jacobian
open Seven.Tower.Norm Seven.Tower.RationalSites Primes.Data Seven.Characters
noncomputable section
namespace Quot
variable {n : ℕ} (Q : Quot n)

abbrev W := geometric.weil Q.π
abbrev ResV (v : Place) (g : rational.Gv v) : Absolute := rational.res v g
def trivialAt (v : Place) := {g : rational.Gv v // Q.π (ResV v g) = 0}

def shifted (v : Place) (i : Cube n) (g : Q.trivialAt v) : Q.H :=
  ⟨Q.lift i * ResV v g.val * (Q.lift i)⁻¹, by
    change Q.π _ = 0
    rw [Q.mul,Q.mul,Q.inv,g.property,add_zero,cube_add_self]⟩

/-- A redundant enumeration of the local tests. Each embedding of the
top field at v is allowed. Conjugate places merely repeat a test. -/
abbrev localSites : Sites where
  G := Q.H
  group := inferInstance
  top := inferInstance
  V := Place × Cube n
  Gv u := Q.trivialAt u.1
  res u := Q.shifted u.1 u.2

abbrev onField : Coeff Q.localSites where
  M := geometric.M
  ab := inferInstance
  act g := geometric.act (g : Q.H).val
  L u := geometric.L u.1
  abv _ := inferInstance
  embed u := (geometric.embed u.1).comp (geometric.act (Q.lift u.2)⁻¹)
  localAct u g := geometric.localAct u.1 (g : Q.trivialAt u.1).val

lemma crossed (x : Q.W.cycles) (g h : Absolute) (i : Cube n) :
    x.val (g*h) i = x.val g i + geometric.act g (x.val h (i + Q.π g)) :=
  congrFun (x.property.2.1 g h) i

lemma projected (x : Q.W.cycles) (g : Q.H) (i : Cube n) (t : Absolute)
    (eq : g.val * Q.lift i = Q.lift i * t) :
    geometric.act (Q.lift i)⁻¹ (x.val g.val 0) =
      x.val t i - (geometric.act t (geometric.act (Q.lift i)⁻¹ (x.val (Q.lift i) 0)) -
        geometric.act (Q.lift i)⁻¹ (x.val (Q.lift i) 0)) := by
  have h := Q.crossed x g.val (Q.lift i) 0
  rw [eq,Q.crossed,Q.proj,zero_add,show Q.π g.val = 0 from g.property,zero_add] at h
  have e : (Q.lift i)⁻¹ * g.val = t * (Q.lift i)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← eq,mul_assoc,mul_inv_cancel,mul_one]
  apply_fun geometric.act (Q.lift i)⁻¹ at h
  rw [map_add,map_add,cancel,← action _ g.val,e,action t] at h
  rw [eq_sub_iff_add_eq,← add_sub_assoc,← h,add_comm]
  abel

end Quot
end
end Seven.Tower.Jacobian
