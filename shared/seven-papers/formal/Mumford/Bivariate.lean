import Mumford.Certificate
import Mathlib.Tactic.LinearCombination

namespace Seven.Mumford

/-- Coefficients in x, each of which is a rational polynomial in the slope m. -/
abbrev BPoly := List QPoly

namespace BPoly

def lift (p : QPoly) : BPoly := p.map (fun a => [a])
def const (p : QPoly) : BPoly := [p]
def X : BPoly := [[], [1]]
def M : QPoly := [0,1]

def add : BPoly → BPoly → BPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => QPoly.add a b :: add p q

def scale (a : QPoly) (p : BPoly) : BPoly := p.map (QPoly.mul a)

def sub (p q : BPoly) : BPoly := add p (scale [-1] q)

def mul : BPoly → BPoly → BPoly
  | [], _ => []
  | a :: p, q => add (scale a q) ([] :: mul p q)

def pow (p : BPoly) : ℕ → BPoly
  | 0 => [[1]]
  | n+1 => mul (pow p n) p

def eval {R : Type*} [CommRing R] [Algebra ℚ R] (m x : R) : BPoly → R
  | [] => 0
  | a :: p => QPoly.eval m a + x * eval m x p

def zeroModulo (F : QPoly) (p : BPoly) : Bool :=
  p.all (fun c => (QPoly.trim (QPoly.remainder F c)).isEmpty)

variable {R : Type*} [CommRing R] [Algebra ℚ R] (m x : R)

@[simp] theorem eval_nil : eval m x [] = 0 := rfl

@[simp] theorem eval_lift (p : QPoly) : eval m x (lift p) = QPoly.eval x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [lift, List.map_cons, eval]
    change _ + x * eval m x (lift p) = _
    rw [ih, QPoly.eval_singleton]
    rfl

@[simp] theorem eval_const (p : QPoly) : eval m x (const p) = QPoly.eval m p := by
  simp [const, eval]

@[simp] theorem eval_X : eval m x X = x := by
  simp [X, eval]

@[simp] theorem eval_M : QPoly.eval m M = m := by
  simp [M, QPoly.eval]

@[simp] theorem eval_add (p q : BPoly) : eval m x (add p q) = eval m x p + eval m x q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, eval, QPoly.eval_add, ih]; ring

@[simp] theorem eval_scale (a : QPoly) (p : BPoly) :
    eval m x (scale a p) = QPoly.eval m a * eval m x p := by
  induction p with
  | nil => simp [scale]
  | cons b p ih =>
    simp only [scale, List.map_cons, eval, QPoly.eval_mul] at *
    rw [ih]
    ring

@[simp] theorem eval_sub (p q : BPoly) :
    eval m x (sub p q) = eval m x p - eval m x q := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem eval_mul (p q : BPoly) :
    eval m x (mul p q) = eval m x p * eval m x q := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    simp only [mul, eval_add, eval_scale, eval, QPoly.eval_nil, zero_add, ih]
    ring

@[simp] theorem eval_pow (p : BPoly) (n : ℕ) :
    eval m x (pow p n) = eval m x p ^ n := by
  induction n with
  | zero => simp [pow, eval]
  | succ n ih => rw [pow, eval_mul, ih, pow_succ]

theorem eval_eq_zero_of_zeroModulo (F : QPoly) (p : BPoly) (hF : QPoly.eval m F = 0)
    (h : zeroModulo F p = true) : eval m x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha : QPoly.trim (QPoly.remainder F a) = [] :=
      List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).1
    have hp : zeroModulo F p = true := (Bool.and_eq_true_iff.mp h).2
    have he := QPoly.verify m hF (p := a) (q := []) ha
    simp [eval, he, ih hp]

/-- Horner remainder by x² + ax + b, recorded as (constant, linear coefficient). -/
def remQuadratic (a b : QPoly) (p : BPoly) : QPoly × QPoly :=
  p.foldr (fun c s =>
    (QPoly.sub c (QPoly.mul b s.2), QPoly.sub s.1 (QPoly.mul a s.2))) ([], [])

theorem eval_remQuadratic (a b : QPoly) (p : BPoly)
    (h : x ^ 2 + QPoly.eval m a * x + QPoly.eval m b = 0) :
    eval m x p = QPoly.eval m (remQuadratic a b p).1 +
      x * QPoly.eval m (remQuadratic a b p).2 := by
  induction p with
  | nil => simp [remQuadratic]
  | cons c p ih =>
    change QPoly.eval m c + x * eval m x p =
      QPoly.eval m (QPoly.sub c (QPoly.mul b (remQuadratic a b p).2)) +
        x * QPoly.eval m (QPoly.sub (remQuadratic a b p).1 (QPoly.mul a (remQuadratic a b p).2))
    simp only [QPoly.eval_sub, QPoly.eval_mul, ih]
    linear_combination QPoly.eval m (remQuadratic a b p).2 * h

/-- Norm of the linear remainder in the monic quadratic algebra. -/
def quadNorm (a b : QPoly) (p : BPoly) : QPoly :=
  let (s, t) := remQuadratic a b p
  QPoly.add (QPoly.sub (QPoly.pow s 2) (QPoly.mul (QPoly.mul a s) t))
    (QPoly.mul b (QPoly.pow t 2))

end BPoly
end Seven.Mumford

