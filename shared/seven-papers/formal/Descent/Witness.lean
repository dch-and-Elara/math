import Descent.LocalSquare
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum.Prime

namespace Seven.Descent

set_option linter.style.haveILetI false

inductive Side where
  | J | B
  deriving DecidableEq, Repr

def Side.quartic {R : Type*} [Ring R] (side : Side) (x : R) : R :=
  match side with
  | .J => x^4 - 76*x^3 - 306*x^2 - 316*x - 71
  | .B => x^4 - 60*x^3 + 798*x^2 - 3852*x + 297

def Side.curve {R : Type*} [Ring R] (side : Side) (d x : R) : R :=
  d*x*side.quartic x

abbrev IntQuad (a b : ℤ) := QuadraticAlgebra ℤ a b

inductive Witness where
  | branch
  | real (x : ℤ)
  | rational (x : ℤ) (e : ℕ) (u root : ℤ)
  | quadratic (a b x y : ℤ) (e : ℕ) (u v r s : ℤ)
  deriving DecidableEq, Repr

namespace Witness

def abscissa : Witness → ℤ × ℤ
  | .branch => (0,0)
  | .real x | .rational x .. => (x,0)
  | .quadratic _ _ x y .. => (x,y)

/-- A coordinate in the quartic squareclass algebra. The quadratic case is a norm. -/
def squareclassRepresentative {R : Type*} [CommRing R] (d : ℤ) (θ : R) : Witness → R
  | .branch => -(d : R)*θ
  | .real x | .rational x .. => (d : R) * ((x : R)-θ)
  | .quadratic a b x y .. => ((x : R)-θ)^2 + (b : R)*((x : R)-θ)*(y : R) - (a : R)*(y : R)^2

theorem quadratic_representative_norm {R : Type*} [CommRing R]
    (d a b x y : ℤ) (e : ℕ) (u v r s : ℤ) (θ : R) :
    squareclassRepresentative d θ (.quadratic a b x y e u v r s) =
      (⟨(x : R)-θ,y⟩ : QuadraticAlgebra R (a : R) (b : R)).norm := by
  simp [squareclassRepresentative, QuadraticAlgebra.norm, pow_two, mul_assoc]

def precision (p : ℕ) : ℤ := if p = 2 then 8 else p

def check (side : Side) (d : ℤ) (p : ℕ) : Witness → Bool
  | .branch => true
  | .real x => decide (p = 0 ∧ 0 < side.curve d x)
  | .rational x e u r =>
    decide (p ≠ 0 ∧ side.curve d x = (p : ℤ)^(2*e)*u ∧ ¬(p : ℤ) ∣ r ∧
      precision p ∣ u-r^2)
  | .quadratic a b x y e u v r s =>
    let value := side.curve (d : IntQuad a b) ⟨x,y⟩
    decide (p ≠ 0 ∧ value.re = (p : ℤ)^(2*e)*u ∧ value.im = (p : ℤ)^(2*e)*v ∧
      ¬(p : ℤ) ∣ r*r+b*r*s-a*s*s ∧
      precision p ∣ u-(r*r+a*s*s) ∧ precision p ∣ v-(r*s+s*r+b*s*s))

/-- The output of the witness check is a genuine point over the indicated archimedean or
    p-adic algebra. No square predicate supplied by the generator is assumed. -/
def Point (side : Side) (d : ℤ) (p : ℕ) (_hp : p = 0 ∨ Nat.Prime p) : Witness → Prop
  | .branch => side.curve d (0 : ℤ) = 0
  | .real x => IsSquare (side.curve (d : ℝ) (x : ℝ))
  | .rational x .. =>
    ∀ h : Nat.Prime p, letI : Fact p.Prime := ⟨h⟩
      IsSquare (side.curve (d : ℤ_[p]) (x : ℤ_[p]))
  | .quadratic a b x y .. =>
    ∀ h : Nat.Prime p, letI : Fact p.Prime := ⟨h⟩
      IsSquare (side.curve (d : Padic.Quad p a b) (Padic.qmk p a b x y))

theorem curve_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (side : Side) (d x : R) : φ (side.curve d x) = side.curve (φ d) (φ x) := by
  cases side <;> simp [Side.curve, Side.quartic, map_ofNat]

private noncomputable def intQuadMap (p : ℕ) [Fact p.Prime] (a b : ℤ) : IntQuad a b →+* Padic.Quad p a b where
  toFun z := ⟨z.re,z.im⟩
  map_zero' := QuadraticAlgebra.ext (by simp) (by simp)
  map_one' := QuadraticAlgebra.ext (by rfl) (by rfl)
  map_add' x y := QuadraticAlgebra.ext (by simp) (by simp)
  map_mul' x y := QuadraticAlgebra.ext (by simp) (by simp)

theorem check_sound (side : Side) (d : ℤ) (p : ℕ) (hp : p = 0 ∨ Nat.Prime p)
    (w : Witness) (h : check side d p w = true) : Point side d p hp w := by
  cases w with
  | branch => simp [Point, Side.curve]
  | real x =>
    have hh : p = 0 ∧ 0 < side.curve d x := of_decide_eq_true h
    have hmap := curve_map (Int.castRingHom ℝ) side d x
    change ((side.curve d x : ℤ) : ℝ) = side.curve (d : ℝ) (x : ℝ) at hmap
    rw [Point, ← hmap]
    exact ⟨Real.sqrt _, (Real.mul_self_sqrt (by exact_mod_cast hh.2.le)).symm⟩
  | rational x e u r =>
    have hh : p ≠ 0 ∧ side.curve d x = (p : ℤ)^(2*e)*u ∧ ¬(p : ℤ) ∣ r ∧
        precision p ∣ u-r^2 := of_decide_eq_true h
    change ∀ h : Nat.Prime p, letI : Fact p.Prime := ⟨h⟩
      IsSquare (side.curve (d : ℤ_[p]) (x : ℤ_[p]))
    intro hprime
    letI : Fact p.Prime := ⟨hprime⟩
    obtain ⟨_, he, hr, hd⟩ := hh
    have hu : IsSquare (u : ℤ_[p]) := by
      by_cases h2 : p = 2
      · subst p
        exact Padic.scalar_two u r hr (by simpa [precision] using hd)
      · exact Padic.scalar_odd p u r h2 hr (by simpa [precision, h2] using hd)
    have hmap := curve_map (Int.castRingHom ℤ_[p]) side d x
    change ((side.curve d x : ℤ) : ℤ_[p]) = side.curve (d : ℤ_[p]) (x : ℤ_[p]) at hmap
    have he' : ((side.curve d x : ℤ) : ℤ_[p]) = (p : ℤ_[p])^(e*2)*(u : ℤ_[p]) := by
      exact_mod_cast (show side.curve d x = (p : ℤ)^(e*2)*u by simpa only [mul_comm 2 e] using he)
    rw [← hmap, he', pow_mul]
    exact (IsSquare.sq _).mul hu
  | quadratic a b x y e u v r s =>
    let value := side.curve (d : IntQuad a b) ⟨x,y⟩
    have hh : p ≠ 0 ∧ value.re = (p : ℤ)^(2*e)*u ∧ value.im = (p : ℤ)^(2*e)*v ∧
        ¬(p : ℤ) ∣ r*r+b*r*s-a*s*s ∧
        precision p ∣ u-(r*r+a*s*s) ∧ precision p ∣ v-(r*s+s*r+b*s*s) :=
      of_decide_eq_true h
    change ∀ h : Nat.Prime p, letI : Fact p.Prime := ⟨h⟩
      IsSquare (side.curve (d : Padic.Quad p a b) (Padic.qmk p a b x y))
    intro hprime
    letI : Fact p.Prime := ⟨hprime⟩
    obtain ⟨_, he, hf, hu, hr, hi⟩ := hh
    have hv : IsSquare (Padic.qmk p a b u v) := by
      by_cases h2 : p = 2
      · subst p
        exact Padic.quad_two a b u v r s hu (by simpa [precision] using hr)
          (by simpa [precision] using hi)
      · exact Padic.quad_odd p a b u v r s h2 hu (by simpa [precision, h2] using hr)
          (by simpa [precision, h2] using hi)
    have hval : value = ((p : IntQuad a b)^(2*e)) * ⟨u,v⟩ := by
      have heq : (p : IntQuad a b)^(2*e) = ⟨(p : ℤ)^(2*e),0⟩ := by
        change (algebraMap ℤ (IntQuad a b) (p : ℤ))^(2*e) = _
        rw [← map_pow]
        rfl
      calc
        value = (⟨(p : ℤ)^(2*e),0⟩ : IntQuad a b) * ⟨u,v⟩ :=
          QuadraticAlgebra.ext (by simpa only [QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero] using he)
            (by simpa only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero] using hf)
        _ = _ := congrArg (fun t : IntQuad a b => t * ⟨u,v⟩) heq.symm
    have hmap := curve_map (intQuadMap p a b) side (d : IntQuad a b) ⟨x,y⟩
    rw [map_intCast] at hmap
    change intQuadMap p a b value = side.curve (d : Padic.Quad p a b) (Padic.qmk p a b x y) at hmap
    rw [← hmap, hval, map_mul, map_pow, map_natCast, mul_comm 2 e, pow_mul]
    exact (IsSquare.sq _).mul hv

end Witness
end Seven.Descent




