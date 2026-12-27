import Tower.ValueCircle
import Tower.NormAdjoint
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

namespace Seven.Tower.CT
open TopPair Seven.Tower.Norm
noncomputable section

def realCast : QZ →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1:ℚ))
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))).comp
      (Rat.castHom ℝ).toAddMonoidHom) (by
      intro x hx
      obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      change (((↑(k • (1:ℚ)) : ℝ)) : AddCircle (1:ℝ)) = 0
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨k,by simp⟩)

theorem real_inj : Function.Injective realCast := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ q =>
    change ((q : ℝ) : AddCircle (1:ℝ)) = 0 → (q : QZ) = 0
    rw [AddCircle.coe_eq_zero_iff,AddCircle.coe_eq_zero_iff]
    rintro ⟨n,hn⟩
    exact ⟨n,by simp only [zsmul_eq_mul,mul_one] at hn ⊢;exact_mod_cast hn⟩

def exponential : AddChar QZ ℂ :=
  Circle.coeHom.compAddChar (AddCircle.toCircle_addChar.compAddMonoidHom realCast)

theorem exp_inj : Function.Injective exponential := by
  intro x y h
  exact real_inj (AddCircle.injective_toCircle one_ne_zero (Subtype.ext h))

structure Form (A : Type) [AddCommGroup A] where
  b : A →+ A →+ QZ
  alt : ∀ x, b x x = 0
  nd : Finite A → ∀ x, (∀ y, b x y = 0) → x = 0

variable {A B U : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup U]
namespace Form

def char (P : Form A) : A →+ AddChar A ℂ where
  toFun x := exponential.compAddMonoidHom (P.b x)
  map_zero' := by
    ext y
    simp
  map_add' x y := by
    ext z
    simp [AddChar.map_add_eq_mul]

theorem inj (P : Form A) (ha : Finite A) : Function.Injective P.char := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  apply P.nd ha
  intro y
  exact exp_inj ((AddChar.eq_zero_iff.mp h y).trans exponential.map_zero_eq_one.symm)

theorem skew (P : Form A) (x y : A) : P.b x y = - P.b y x := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  simpa [map_add,P.alt] using P.alt (x+y)

end Form

def toPairings (Q : Maps A B U) (a : Form A) (b : Form B) (u : Form U)
    (adjA : ∀ x y, u.b (Q.i x) y = a.b x (Q.n y))
    (adjB : ∀ x y, u.b (Q.j x) y = b.b x (Q.m y))
    (ha : Finite A) (hb : Finite B) (hu : Finite U) : Pairings Q where
  a := a.char
  b := b.char
  u := u.char
  ndA := a.inj ha
  ndB := b.inj hb
  ndU := u.inj hu
  adjA y x := congrArg exponential (by rw [a.skew,u.skew y,adjA])
  adjB y x := congrArg exponential (by rw [b.skew,u.skew y,adjB])

end
#print axioms toPairings
end Seven.Tower.CT
