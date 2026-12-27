import Tower.DualLabels

namespace Seven.Tower.Isogeny
open Seven.Descent Seven.Descent.Global Seven.Tower.Dual
noncomputable section

def conjugation (c : Bool) : S ≃ₐ[ℚ] S :=
  if c then QuadraticAlgebra.starAlgEquiv else AlgEquiv.refl

def relativeNorm (a : Side) : K a →* S := QuadraticAlgebra.norm

theorem relativeNorm_eq (a : Side) (x : K a) :
    relativeNorm a x = Algebra.norm S x :=
  (Algebra.norm_quadraticAlgebra_apply x).symm

theorem norm_product (a : Side) (x : K a) :
    algebraMap S (K a) (relativeNorm a x) = x * star x :=
  QuadraticAlgebra.algebraMap_norm_eq_mul_star x

def normInto (a b : Side) (c : Bool) : K a →* K b :=
  ((algebraMap S (K b)).toMonoidHom.comp (conjugation c).toMonoidHom).comp (relativeNorm a)

theorem normInto_zero (a b : Side) (c : Bool) : normInto a b c 0 = 0 := by
  change algebraMap S (K b) (conjugation c (relativeNorm a 0)) = 0
  simp [relativeNorm]

theorem normInto_image (c : Bool) (x : F) : normInto .B .J c x = Dual.image c x := by
  cases c
  · rfl
  · change (⟨star x.norm,0⟩ : E) = ⟨⟨x.norm.re,-x.norm.im⟩,0⟩
    have h : star x.norm = (⟨x.norm.re,-x.norm.im⟩ : S) :=
      QuadraticAlgebra.ext (by simp) rfl
    rw [h]

section Squares
variable {A B : Type*} [Field A] [Field B]

/-- Multiplicative maps act on squareclasses through their maps on units. -/
def sqMonoid (f : A →* B) : Sq A →* Sq B :=
  QuotientGroup.lift (powMonoidHom (α := Aˣ) 2).range
    ((quotient B).comp (Units.map f)) (by
      rintro _ ⟨u,rfl⟩
      rw [MonoidHom.mem_ker]
      change quotient B (Units.map f (u^2)) = 1
      rw [map_pow,← cl_unit,cl_eq]
      exact ⟨(Units.map f u : B),by simp [sq]⟩)

theorem sqMonoid_cl (f : A →* B) (h0 : f 0 = 0) (x : A) :
    sqMonoid f (cl x) = cl (f x) := by
  by_cases hx : x = 0
  · simp [hx,h0,cl]
  let u := Units.mk0 x hx
  change sqMonoid f (cl (u : A)) = cl ((Units.map f u : B))
  rw [cl_unit,cl_unit]
  rfl

end Squares

def transfer (a b : Side) (c : Bool) : Additive (Sq (K a)) →+ Additive (Sq (K b)) :=
  (sqMonoid (normInto a b c)).toAdditive

theorem transfer_cl (a b : Side) (c : Bool) (x : K a) :
    transfer a b c (Additive.ofMul (cl x)) = Additive.ofMul (cl (normInto a b c x)) :=
  congrArg Additive.ofMul (sqMonoid_cl _ (normInto_zero a b c) x)

theorem transfer_dual (c : Bool) (x : F) :
    transfer .B .J c (Additive.ofMul (cl x)) = Additive.ofMul (cl (Dual.image c x)) := by
  rw [transfer_cl,normInto_image]

end
end Seven.Tower.Isogeny
