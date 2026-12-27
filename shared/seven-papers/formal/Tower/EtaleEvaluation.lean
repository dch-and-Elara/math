import Tower.EtaleSize

namespace Seven.Tower.Ambient
open Seven.Descent Seven.Descent.Global Seven.Tower.RationalSites
noncomputable section
variable {C : Norm.Coeff rational} {a : Side} {v : RecordedPlace}

abbrev Coordinate (C : Norm.Coeff rational) (a : Side) (v : RecordedPlace) :=
  LocalH C (place v.val) ≃+ Additive (Fibre a v.val.val)

def Evaluates (e : Coordinate C a v) (b : K a) : Prop :=
  ∃ P, e (connectLocal C (place v.val) P) =
    Additive.ofMul (localize a v.val.val (cl b))

def scaledNorm (a : Side) (d A B x y : ℤ) : K a :=
  (⟨(d : K a)*((x : K a)-theta a), (d : K a)*(y : K a)⟩ :
    QuadraticAlgebra (K a) (A : K a) (B : K a)).norm

/-- The two affine evaluation rules. In the quadratic case the point
may live over a split étale algebra and both factors are included. -/
structure Evaluation (e : Coordinate C a v) (d : ℤ) : Prop where
  real : v.val.val = 0 → ∀ x : ℤ, x ≠ 0 → IsSquare (a.curve (d : ℝ) (x : ℝ)) →
    (d : K a) * (x-theta a) ≠ 0 → Evaluates e ((d : K a) * (x-theta a))
  padic : ∀ hp : v.val.val.Prime, letI : Fact v.val.val.Prime := ⟨hp⟩
    ∀ x : ℤ, x ≠ 0 → IsSquare (a.curve (d : ℤ_[v.val.val]) (x : ℤ_[v.val.val])) →
    (d : K a) * (x-theta a) ≠ 0 → Evaluates e ((d : K a) * (x-theta a))
  trace : ∀ hp : v.val.val.Prime, letI : Fact v.val.val.Prime := ⟨hp⟩
    ∀ A B x y : ℤ, B^2 + 4*A ≠ 0 → x^2 + B*x*y - A*y^2 ≠ 0 →
      IsSquare (a.curve (d : Padic.Quad v.val.val A B) (Padic.qmk v.val.val A B x y)) →
      scaledNorm a d A B x y ≠ 0 → Evaluates e (scaledNorm a d A B x y)

theorem Evaluation.witness {d : ℤ} (hd : d ≠ 0) {e : Coordinate C a v}
    (E : Evaluation e d) (branch : Evaluates e (-(d : K a)*theta a))
    (w : Witness) (ok : w.check a d v.val.val = true)
    (hp : w.Point a d v.val.val v.val.property) (away : Global.Witness.avoidsZero w)
    (ne : w.squareclassRepresentative d (theta a) ≠ 0) :
    Evaluates e (w.squareclassRepresentative d (theta a)) := by
  cases w with
  | branch => exact branch
  | real x =>
    simp only [Witness.check,decide_eq_true_eq] at ok
    exact E.real ok.1 x away hp ne
  | rational x k u r =>
    simp only [Witness.check,decide_eq_true_eq] at ok
    have prime := v.val.property.resolve_left ok.1
    exact E.padic prime x away (hp prime) ne
  | quadratic A B x y k u w r s =>
    simp only [Witness.check,decide_eq_true_eq] at ok
    have prime := v.val.property.resolve_left ok.1
    have nd : (d : K a) ≠ 0 := Int.cast_ne_zero.mpr hd
    let t := Witness.quadratic A B x y k u w r s
    have h : scaledNorm a d A B x y = (d : K a)^2 * t.squareclassRepresentative d (theta a) :=
      scaled_quadratic_norm (d : K a) (theta a) A B x y k u w r s
    have nz : scaledNorm a d A B x y ≠ 0 :=
      h.trans_ne (mul_ne_zero (pow_ne_zero 2 nd) ne)
    have out := E.trace prime A B x y away.2 away.1 (hp prime) nz
    unfold Evaluates at out
    rw [h,pow_two,cl_mul (mul_ne_zero nd nd) ne,cl_mul nd nd,sq_id,one_mul] at out
    exact out

end
#print axioms Evaluation.witness
end Seven.Tower.Ambient
