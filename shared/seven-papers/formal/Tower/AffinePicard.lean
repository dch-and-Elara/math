import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.Tactic.ComputeDegree

namespace Seven.Tower.Jacobian
open Polynomial
noncomputable section

def curve (K : Type) [Field K] : K[X] :=
  X * (X^4 - 76*X^3 - 306*X^2 - 316*X - 71)

abbrev Coord (K : Type) [Field K] := QuadraticAlgebra K[X] (curve K) 0

variable {K E H : Type} [Field K] [Field E] [Field H]

lemma degree_curve : (curve K).natDegree = 5 := by
  unfold curve
  compute_degree!

lemma curve_ne : curve K ≠ 0 := by
  intro h
  have he := degree_curve (K:=K)
  simp [h] at he

lemma norm_zero (x : Coord K) (h : x.norm = 0) : x = 0 := by
  have he : x.re^2 = curve K * x.im^2 := by
    simpa only [QuadraticAlgebra.norm_def,zero_mul,add_zero,sub_eq_zero,mul_assoc,pow_two] using h
  by_cases hi : x.im = 0
  · rw [hi,zero_pow (by decide : 2 ≠ 0),mul_zero] at he
    exact QuadraticAlgebra.ext (by by_contra hn; exact pow_ne_zero 2 hn he) hi
  have hd := congrArg Polynomial.natDegree he
  rw [natDegree_mul curve_ne (pow_ne_zero _ hi),natDegree_pow,natDegree_pow,degree_curve] at hd
  omega

instance domain : IsDomain (Coord K) := by
  have hz : NoZeroDivisors (Coord K) := by
    constructor
    intro x y h
    have hn := congrArg QuadraticAlgebra.norm h
    rw [map_mul,QuadraticAlgebra.norm_zero,mul_eq_zero] at hn
    exact hn.imp (norm_zero _) (norm_zero _)
  exact IsDomain.mk

def baseChange (f : K →+* E) : Coord K →+* Coord E where
  toFun x := ⟨x.re.map f,x.im.map f⟩
  map_zero' := by ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact Polynomial.map_one f
    · exact Polynomial.map_zero f
  map_add' := by intros; ext <;> simp
  map_mul' := by
    intro x y
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;>
      simp [curve,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

lemma injective (f : K →+* E) : Function.Injective (baseChange f) := by
  intro x y h
  apply QuadraticAlgebra.ext
  · exact Polynomial.map_injective f f.injective (congrArg QuadraticAlgebra.re h)
  · exact Polynomial.map_injective f f.injective (congrArg QuadraticAlgebra.im h)

/-- With the unique point at infinity as origin, use the ideal class
group of the affine open for geometric degree-zero divisor classes. -/
abbrev Pic (K : Type) [Field K] := Additive (ClassGroup (Coord K))

def send (f : K →+* E) : Pic K →+ Pic E :=
  (ClassGroup.map (baseChange f) (injective f)).toAdditive

theorem id (x : Pic K) : send (RingHom.id K) x = x := by
  have he : baseChange (RingHom.id K) = RingHom.id _ := by
    apply RingHom.ext
    intro z
    ext <;> simp [baseChange]
  unfold send
  simp only [he]
  exact ClassGroup.map_id _

theorem comp (f : K →+* E) (g : E →+* H) (x : Pic K) :
    send g (send f x) = send (g.comp f) x := by
  have he : baseChange (g.comp f) = (baseChange g).comp (baseChange f) := by
    apply RingHom.ext
    intro z
    ext <;> simp [baseChange,Polynomial.map_map]
  unfold send
  simp only [he]
  exact ClassGroup.map_map (baseChange f) (injective f) (baseChange g) (injective g) x.toMul

end
#print axioms domain
#print axioms comp
end Seven.Tower.Jacobian
