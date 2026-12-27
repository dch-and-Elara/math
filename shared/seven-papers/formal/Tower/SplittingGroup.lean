import Tower.GeometricPoints

namespace Seven.Tower.Jacobian
open Seven.Tower.Norm Seven.Tower.RationalSites Primes.Data Seven.Characters
noncomputable section

variable {n : ℕ}

structure Quot (n : ℕ) where
  π : Absolute → Cube n
  mul : ∀ g h, π (g*h) = π g + π h
  lc : IsLocallyConstant π
  onto : Function.Surjective π

namespace Quot
variable (Q : Quot n)

@[simp] lemma unit : Q.π 1 = 0 := by
  have h := Q.mul 1 1
  simp only [one_mul] at h
  exact (add_left_cancel (show Q.π 1 + Q.π 1 = Q.π 1 + 0 by rw [← h,add_zero]))

@[simp] lemma inv (g : Absolute) : Q.π g⁻¹ = Q.π g := by
  refine add_right_cancel (b := Q.π g) ?_
  rw [← Q.mul,inv_mul_cancel,Q.unit,cube_add_self]

def H : Subgroup Absolute where
  carrier := {g | Q.π g = 0}
  one_mem' := Q.unit
  mul_mem' := by
    intro x y hx hy
    change Q.π (x*y) = 0
    rw [Q.mul,show Q.π x = 0 from hx,show Q.π y = 0 from hy,zero_add]
  inv_mem' := fun {x} hx => (Q.inv x).trans hx

def lift (i : Cube n) : Absolute := if i = 0 then 1 else (Q.onto i).choose

@[simp] lemma proj (i : Cube n) : Q.π (Q.lift i) = i := by
  unfold lift
  split
  · rename_i h
    rw [h,Q.unit]
  exact (Q.onto i).choose_spec

@[simp] lemma lift_zero : Q.lift 0 = 1 := by simp [lift]

def link (i : Cube n) (g : Absolute) : Q.H :=
  ⟨Q.lift i * g * (Q.lift (i + Q.π g))⁻¹, by
    change Q.π _ = 0
    rw [Q.mul,Q.mul,Q.inv,Q.proj,Q.proj,cube_add_self]⟩

lemma chain (i : Cube n) (g h : Absolute) :
    Q.link i (g*h) = Q.link i g * Q.link (i+Q.π g) h := by
  apply Subtype.ext
  simp only [link,Subgroup.coe_mul,Q.mul,add_assoc]
  group

lemma at_zero (g : Q.H) : Q.link 0 g.val = g := by
  apply Subtype.ext
  simp [link,show Q.π g.val = 0 from g.property]

end Quot

lemma action_one (x : geometric.M) : geometric.act 1 x = x := id x

lemma cancel (g : Absolute) (x : geometric.M) :
    geometric.act g⁻¹ (geometric.act g x) = x := by
  rw [← action,inv_mul_cancel,action_one]

variable (F : Primes.Data)

def coords (n : ℕ) (avoid : ¬ F.good 85121) : Quot n :=
  ⟨F.rho n,F.rho_mul n avoid,F.rho_lc n,F.rho_onto n avoid⟩

attribute [local instance] Primes.Data.normNumberField Primes.Data.normGalois
theorem fixed (n : ℕ) (avoid : ¬ F.good 85121) :
    (coords F n avoid).H = (F.K n).fixingSubgroup := by
  ext g
  change F.signature (g.restrictNormal (F.K n)) = 0 ↔ _
  have h1 : F.signature (1 : Gal(F.K n/ℚ)) = 0 := (F.galoisCube avoid n).map_one
  rw [← h1,(F.inj n).eq_iff,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have e := AlgEquiv.restrictNormal_apply (F.K n) g ⟨x,hx⟩
    rw [h] at e
    exact e.symm
  · intro h
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact (AlgEquiv.restrictNormal_apply (F.K n) g x).trans (h x.val x.property)

end
#print axioms fixed
end Seven.Tower.Jacobian
