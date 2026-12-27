import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring

/-! Exact arithmetic certificates for univariate polynomials over ℚ.
Coefficients are stored in ascending order, with trailing zeroes allowed. -/

namespace Seven.Mumford

abbrev QPoly := List ℚ

namespace QPoly

def eval {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) : QPoly → R
  | [] => 0
  | a :: p => algebraMap ℚ R a + x * eval x p

def add : QPoly → QPoly → QPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def scale (a : ℚ) (p : QPoly) : QPoly := p.map (a * ·)

def sub (p q : QPoly) : QPoly := add p (scale (-1) q)

def mul : QPoly → QPoly → QPoly
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

def pow (p : QPoly) : ℕ → QPoly
  | 0 => [1]
  | n+1 => mul (pow p n) p

def comp (p q : QPoly) : QPoly :=
  p.foldr (fun a r => add [a] (mul q r)) []

/-- Remove only trailing zeroes. -/
def trim : QPoly → QPoly
  | [] => []
  | a :: p =>
    match trim p with
    | [] => if a = 0 then [] else [a]
    | b :: q => a :: b :: q

variable {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)

@[simp] theorem eval_nil : eval x [] = 0 := rfl

@[simp] theorem eval_singleton (a : ℚ) : eval x [a] = algebraMap ℚ R a := by
  simp [eval]

@[simp] theorem eval_add (p q : QPoly) : eval x (add p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, eval, map_add, ih]; ring

@[simp] theorem eval_scale (a : ℚ) (p : QPoly) :
    eval x (scale a p) = algebraMap ℚ R a * eval x p := by
  induction p with
  | nil => simp [scale]
  | cons b p ih =>
    simp only [scale, List.map_cons, eval, map_mul] at *
    rw [ih]
    ring

@[simp] theorem eval_sub (p q : QPoly) :
    eval x (sub p q) = eval x p - eval x q := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem eval_mul (p q : QPoly) :
    eval x (mul p q) = eval x p * eval x q := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    simp only [mul, eval_add, eval_scale, eval, map_zero, zero_add, ih]
    ring

@[simp] theorem eval_pow (p : QPoly) (n : ℕ) :
    eval x (pow p n) = eval x p ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [pow, eval_mul, ih, pow_succ]

theorem eval_comp (p q : QPoly) : eval x (comp p q) = eval (eval x q) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change eval x (add [a] (mul q (comp p q))) = _
    rw [eval_add, eval_singleton, eval_mul, ih]
    rfl

@[simp] theorem eval_trim (p : QPoly) : eval x (trim p) = eval x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases h : trim p with
    | nil =>
      have hp : eval x p = 0 := by simpa [h] using ih.symm
      by_cases ha : a = 0 <;> simp [trim, h, ha, eval, hp]
    | cons b q =>
      simp only [trim, h, eval]
      rw [← ih, h, eval]

theorem eval_eq_of_trim_eq {p q : QPoly} (h : trim p = trim q) : eval x p = eval x q := by
  rw [← eval_trim x p, ← eval_trim x q, h]

/-- One long-division step. The soundness below holds without assumptions on the modulus. -/
def cancel (F p : QPoly) : QPoly :=
  if F.length ≤ p.length then
    let c := p.getLastD 0 / F.getLastD 0
    let k := p.length - F.length
    trim (sub p (List.replicate k 0 ++ scale c F))
  else p

def remainder (F p : QPoly) : QPoly :=
  (cancel F)^[p.length] (trim p)

theorem eval_shift (n : ℕ) (p : QPoly) :
    eval x (List.replicate n 0 ++ p) = x ^ n * eval x p := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, eval, ih, pow_succ', mul_assoc]

theorem eval_cancel (F p : QPoly) (hF : eval x F = 0) :
    eval x (cancel F p) = eval x p := by
  unfold cancel
  split
  · simp [eval_shift, hF]
  · rfl

theorem eval_remainder (F p : QPoly) (hF : eval x F = 0) :
    eval x (remainder F p) = eval x p := by
  have hi (n : ℕ) : eval x ((cancel F)^[n] (trim p)) = eval x p := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', eval_cancel x F _ hF, ih]
  exact hi p.length

/-- A zero checked by rational reduction vanishes in every ℚ-algebra at each root of the modulus. -/
theorem verify {F p q : QPoly} (hF : eval x F = 0)
    (h : trim (remainder F p) = trim q) :
    eval x p = eval x q := by
  rw [← eval_remainder x F p hF]
  exact eval_eq_of_trim_eq x h

end QPoly
end Seven.Mumford

