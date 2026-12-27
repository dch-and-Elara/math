import Tower.ReducedOrder
import Mathlib.GroupTheory.Coset.Basic

namespace Seven.Tower.Diagonal
noncomputable section

private theorem pow_two_surjective {A : Type} [AddCommGroup A]
    (double : Function.Surjective fun x : A => (2 : ℕ) • x) (n : ℕ) :
    Function.Surjective fun x : A => (2 ^ n : ℕ) • x := by
  induction n with
  | zero => intro x; exact ⟨x, by simp⟩
  | succ n ih =>
    intro x
    obtain ⟨y, hy⟩ := double x
    obtain ⟨z, hz⟩ := ih y
    change (2 : ℕ) • y = x at hy
    change (2 ^ n : ℕ) • z = y at hz
    refine ⟨z, ?_⟩
    change (2 ^ (n + 1) : ℕ) • z = x
    rw [pow_succ', mul_smul, hz, hy]

private def compKernelEquiv {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (surj : Function.Surjective f) :
    (g.comp f).ker ≃ g.ker × f.ker := by
  let restrict (x : (g.comp f).ker) : g.ker := ⟨f x.val, x.property⟩
  refine (Equiv.sigmaFiberEquiv restrict).symm.trans (Equiv.sigmaEquivProdOfEquiv fun y => ?_)
  refine Equiv.trans ?_ (AddMonoidHom.fiberEquivKerOfSurjective surj y.val)
  exact {
    toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
    invFun := fun x => ⟨⟨x.val, by
      change g (f x.val) = 0
      rw [show f x.val = y.val from x.property]
      exact y.property⟩, Subtype.ext x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

namespace Reduced
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (R : Reduced A) (S : Reduced B)

theorem double_surjective : Function.Surjective fun x : R.π.ker => (2 : ℕ) • x := by
  intro x
  obtain ⟨y, hy, eq⟩ := R.divisible x.val x.property
  exact ⟨⟨y, hy⟩, Subtype.ext eq⟩

private theorem vanishes_on_two_divisible {G : Type} [AddCommGroup G] (f : G →+ A)
    (double : Function.Surjective fun x : G => (2 : ℕ) • x) (x : G) : R.π (f x) = 0 := by
  obtain ⟨n, hn⟩ := bounded R.primary
  obtain ⟨y, hy⟩ := pow_two_surjective double n x
  rw [← hy, map_nsmul, map_nsmul, hn]

/-- The kernel of the reduction is the largest subgroup on which doubling is surjective. -/
theorem le_kernel (H : AddSubgroup A)
    (double : Function.Surjective fun x : H => (2 : ℕ) • x) : H ≤ R.π.ker :=
  fun x hx => R.vanishes_on_two_divisible H.subtype double ⟨x, hx⟩

def mapKernel (f : A →+ B) : R.π.ker →+ S.π.ker :=
  (f.comp R.π.ker.subtype).codRestrict S.π.ker
    (S.vanishes_on_two_divisible (f.comp R.π.ker.subtype) R.double_surjective)

theorem mapKernel_surjective (f : A →+ B) (g : B →+ A)
    (fg : ∀ y, f (g y) = (2 : ℕ) • y) : Function.Surjective (R.mapKernel S f) := by
  intro y
  obtain ⟨z, hz⟩ := S.double_surjective y
  refine ⟨S.mapKernel R g z, Subtype.ext ?_⟩
  exact (fg z.val).trans (congrArg Subtype.val hz)

private def kerTwoEquivDouble : R.kerTwo ≃ (nsmulAddMonoidHom (α := R.π.ker) 2).ker where
  toFun x := ⟨⟨x.val.val, x.property⟩, Subtype.ext x.val.property⟩
  invFun x := ⟨⟨x.val.val, congrArg Subtype.val x.property⟩, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Opposite homomorphisms whose composites double induce equinumerous
two-torsion kernels in the two maximal 2-divisible subgroups. -/
def kerTwoEquiv (f : A →+ B) (g : B →+ A)
    (gf : ∀ x, g (f x) = (2 : ℕ) • x) (fg : ∀ y, f (g y) = (2 : ℕ) • y) :
    R.kerTwo ≃ S.kerTwo := by
  let u := R.mapKernel S f
  let v := S.mapKernel R g
  have vu : v.comp u = nsmulAddMonoidHom 2 := by
    apply AddMonoidHom.ext
    intro x
    exact Subtype.ext (gf x.val)
  have uv : u.comp v = nsmulAddMonoidHom 2 := by
    apply AddMonoidHom.ext
    intro y
    exact Subtype.ext (fg y.val)
  have eR : R.kerTwo ≃ v.ker × u.ker :=
    R.kerTwoEquivDouble.trans (vu ▸ compKernelEquiv u v (R.mapKernel_surjective S f g fg))
  have eS : S.kerTwo ≃ u.ker × v.ker :=
    S.kerTwoEquivDouble.trans (uv ▸ compKernelEquiv v u (S.mapKernel_surjective R g f gf))
  exact eR.trans ((Equiv.prodComm _ _).trans eS.symm)

theorem corank (f : A →+ B) (g : B →+ A)
    (gf : ∀ x, g (f x) = (2 : ℕ) • x) (fg : ∀ y, f (g y) = (2 : ℕ) • y) :
    Nat.card R.kerTwo = Nat.card S.kerTwo :=
  Nat.card_congr (R.kerTwoEquiv S f g gf fg)

abbrev kerTwoPow (n : ℕ) := (nsmulAddMonoidHom (α := R.π.ker) (2 ^ n)).ker

theorem card_kerTwoPow (n : ℕ) : Nat.card (R.kerTwoPow n) = Nat.card R.kerTwo ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.card_eq_one_iff_exists]
    refine ⟨0, fun x => Subtype.ext ?_⟩
    have hx : (2 ^ 0 : ℕ) • x.val = 0 := x.property
    simpa using hx
  | succ n ih =>
    let f := nsmulAddMonoidHom (α := R.π.ker) 2
    let g := nsmulAddMonoidHom (α := R.π.ker) (2 ^ n)
    have comp : g.comp f = nsmulAddMonoidHom (2 ^ (n + 1)) := by
      apply AddMonoidHom.ext
      intro x
      change (2 ^ n : ℕ) • ((2 : ℕ) • x) = (2 ^ (n + 1) : ℕ) • x
      rw [pow_succ, mul_smul]
    have e : R.kerTwoPow (n + 1) ≃ R.kerTwoPow n × R.kerTwo :=
      (comp ▸ compKernelEquiv f g R.double_surjective).trans
        (Equiv.prodCongr (Equiv.refl _) R.kerTwoEquivDouble.symm)
    rw [Nat.card_congr e, Nat.card_prod, ih, pow_succ]

end Reduced
end

#print axioms Reduced.le_kernel
#print axioms Reduced.corank
#print axioms Reduced.card_kerTwoPow
end Seven.Tower.Diagonal
