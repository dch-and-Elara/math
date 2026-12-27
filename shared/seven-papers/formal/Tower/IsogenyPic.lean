import Tower.DoubleHom
import Descent.GlobalCurve

namespace Seven.Tower.Isogeny
open Seven.Descent Seven.Descent.Global Seven.Tower.Norm
  Seven.Tower.RationalSites Seven.Tower.Primes.Data Polynomial
noncomputable section

/-- A quintic affine model with its functorial polynomial over coefficient fields. -/
structure OddModel where
  polynomial : (k : Type) → [Field k] → k[X]
  map_polynomial : ∀ {k k' : Type} [Field k] [Field k'] (f : k →+* k'),
    (polynomial k).map f = polynomial k'
  degree : ∀ (k : Type) [Field k], (polynomial k).natDegree = 5
  separable : (polynomial ℚ).Separable

namespace OddModel
variable (P : OddModel) {k k' : Type} [Field k] [Field k']

abbrev Coord (k : Type) [Field k] := QuadraticAlgebra k[X] (P.polynomial k) 0

instance : IsDomain (P.Coord k) := by
  have hP : P.polynomial k ≠ 0 := by
    intro h
    have e := P.degree k
    rw [h,natDegree_zero] at e
    contradiction
  have norm_zero (x : P.Coord k) (h : x.norm = 0) : x = 0 := by
    have e : x.re^2 = P.polynomial k * x.im^2 := by
      simpa only [QuadraticAlgebra.norm_def,zero_mul,add_zero,sub_eq_zero,mul_assoc,pow_two] using h
    by_cases hi : x.im = 0
    · rw [hi,zero_pow (by decide : 2 ≠ 0),mul_zero] at e
      exact QuadraticAlgebra.ext (by by_contra hn; exact pow_ne_zero _ hn e) hi
    have he := congrArg Polynomial.natDegree e
    rw [natDegree_mul hP (pow_ne_zero _ hi),natDegree_pow,natDegree_pow,P.degree] at he
    omega
  have : NoZeroDivisors (P.Coord k) := ⟨fun {x y} h => by
    have e := congrArg QuadraticAlgebra.norm h
    rw [map_mul,QuadraticAlgebra.norm_zero,mul_eq_zero] at e
    exact e.imp (norm_zero _) (norm_zero _)⟩
  exact IsDomain.mk

def baseChange (f : k →+* k') : P.Coord k →+* P.Coord k' where
  toFun x := ⟨x.re.map f,x.im.map f⟩
  map_zero' := by ext <;> simp
  map_one' := QuadraticAlgebra.ext (Polynomial.map_one f) (Polynomial.map_zero f)
  map_add' := by intros; ext <;> simp
  map_mul' := by
    intro x y
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      P.map_polynomial f]

lemma baseChange_inj (f : k →+* k') : Function.Injective (P.baseChange f) := by
  intro x y h
  exact QuadraticAlgebra.ext
    (Polynomial.map_injective f f.injective (congrArg QuadraticAlgebra.re h))
    (Polynomial.map_injective f f.injective (congrArg QuadraticAlgebra.im h))

abbrev Pic (k : Type) [Field k] := Additive (ClassGroup (P.Coord k))

def send (f : k →+* k') : P.Pic k →+ P.Pic k' :=
  (ClassGroup.map (P.baseChange f) (P.baseChange_inj f)).toAdditive

def geometric : Coeff rational where
  M := P.Pic L
  ab := inferInstance
  act g := P.send g.toRingEquiv.toRingHom
  L v := P.Pic (Jacobian.Lᵥ v)
  abv _ := inferInstance
  embed v := P.send (Jacobian.incl v).toRingHom
  localAct v g := P.send (Jacobian.gal v g).toRingEquiv.toRingHom

end OddModel

def source : OddModel where
  polynomial k _ := Jacobian.curve k
  map_polynomial f := by simp [Jacobian.curve]
  degree _ _ := Jacobian.degree_curve
  separable := by
    have h := monic_separable_q .J 1 (by norm_num)
    simpa [Jacobian.curve,monicQuintic,monicQuartic] using h

def target : OddModel where
  polynomial k _ := Pairing.neighborPolynomial (1:k)
  map_polynomial f := by simp [Pairing.neighborPolynomial]
  degree _ _ := Pairing.neighbor_degree 1 one_ne_zero
  separable := by
    have h := monic_separable_q .B 1 (by norm_num)
    simpa [Pairing.neighborPolynomial,monicQuintic,monicQuartic] using h

theorem source_geometric : source.geometric = Jacobian.geometric := rfl
theorem target_geometric : target.geometric = RicNeighbor.geometric := rfl

namespace Ambient
variable {C D : Coeff rational}

def twistHom (f : C.Hom D) (d : ℚ) : (twisted C d).Hom (twisted D d) where
  f := f.f
  fv := f.fv
  eqv g x := by
    change C.M at x
    change f.f ((if character d g then -C.act g else C.act g) x) =
      (if character d g then -D.act g else D.act g) (f.f x)
    split
    · change f.f (-(C.act g x)) = -(D.act g (f.f x))
      rw [map_neg,f.eqv]
    · exact f.eqv g x
  eqv_v v g x := by
    change C.L v at x
    change f.fv v ((if character d (rational.res v g) then -C.localAct v g else C.localAct v g) x) =
      (if character d (rational.res v g) then -D.localAct v g else D.localAct v g) (f.fv v x)
    split
    · change f.fv v (-(C.localAct v g x)) = -(D.localAct v g (f.fv v x))
      rw [map_neg,f.eqv_v]
    · exact f.eqv_v v g x
  nat := f.nat

def twistDuality (P : Seven.Tower.Ambient.Duality C D) (d : ℚ) :
    Seven.Tower.Ambient.Duality (twisted C d) (twisted D d) :=
  ⟨twistHom P.f d,twistHom P.g d,P.gf,P.fg⟩

end Ambient
end
end Seven.Tower.Isogeny
