import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

namespace Seven.Descent

abbrev IPoly := List ℤ

namespace IPoly

def eval {R : Type*} [CommRing R] (t : R) : IPoly → R
  | [] => 0
  | c::cs => (c : R) + t * eval t cs

def add : IPoly → IPoly → IPoly
  | [], z => z
  | u, [] => u
  | a::u, b::v => (a+b)::add u v

def scale (a : ℤ) (v : IPoly) : IPoly := v.map (a*·)
def sub (u v : IPoly) : IPoly := add u (scale (-1) v)

def mul : IPoly → IPoly → IPoly
  | [], _ => []
  | a::u, v => add (scale a v) (0::mul u v)

def trim : IPoly → IPoly
  | [] => []
  | a::u =>
    match trim u with
    | [] => if a=0 then [] else [a]
    | b::v => a::b::v

def red (p : ℕ) (u : IPoly) : IPoly := trim (u.map (fun z => z % p))

/-- One division step for an integer monic polynomial. Soundness also holds without monicity. -/
def cancel (F u : IPoly) : IPoly :=
  if F.length ≤ u.length then
    trim (sub u (List.replicate (u.length-F.length) 0 ++ scale (u.getLastD 0) F))
  else u

def rem (F u : IPoly) : IPoly := (cancel F)^[u.length] (trim u)

def mulRed (p : ℕ) (F u v : IPoly) : IPoly := red p (rem F (mul u v))

def powRed (p : ℕ) (F u : IPoly) (n : ℕ) : IPoly :=
  if h : n = 0 then [1]
  else
    let v := powRed p F u (n/2)
    let q := mulRed p F v v
    if n % 2 = 0 then q else mulRed p F q u
termination_by n
decreasing_by omega

variable {R : Type*} [CommRing R] (x : R)

@[simp] theorem eval_nil : eval x [] = 0 := rfl

@[simp] theorem eval_add (a b : IPoly) : eval x (add a b) = eval x a + eval x b := by
  induction a generalizing b with
  | nil => simp [add]
  | cons c cs ih =>
    cases b with
    | nil => simp [add]
    | cons d ds => simp only [add, eval, Int.cast_add, ih]; ring

@[simp] theorem eval_scale (a : ℤ) (v : IPoly) : eval x (scale a v) = (a : R) * eval x v := by
  induction v with
  | nil => simp [scale]
  | cons c cs ih =>
    simp only [scale, List.map_cons, eval, Int.cast_mul] at *
    rw [ih]
    ring

@[simp] theorem eval_mul (u v : IPoly) : eval x (mul u v) = eval x u * eval x v := by
  induction u with
  | nil => simp [mul]
  | cons a us ih =>
    simp only [mul, eval_add, eval_scale, eval, Int.cast_zero, zero_add, ih]
    ring

@[simp] theorem eval_sub (u v : IPoly) : eval x (sub u v) = eval x u - eval x v := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem eval_trim (u : IPoly) : eval x (trim u) = eval x u := by
  induction u with
  | nil => rfl
  | cons a us ih =>
    cases h : trim us with
    | nil =>
      have hz : eval x us = 0 := by simpa [h] using ih.symm
      by_cases ha : a=0 <;> simp [trim, h, ha, eval, hz]
    | cons b bs =>
      simp only [trim, h, eval]
      rw [← ih, h, eval]

theorem eval_red (p : ℕ) (u : IPoly) (hp : (p : R) = 0) : eval x (red p u) = eval x u := by
  unfold red
  rw [eval_trim]
  induction u with
  | nil => rfl
  | cons a us ih =>
    simp only [List.map_cons, eval, ih]
    have h := congrArg (fun z : ℤ => (z : R)) (Int.emod_add_mul_ediv a p)
    push_cast at h
    simpa [hp] using h

theorem eval_shift (n : ℕ) (v : IPoly) : eval x (List.replicate n 0 ++ v) = x^n * eval x v := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, eval, ih, pow_succ', mul_assoc]

theorem eval_rem (F u : IPoly) (hF : eval x F = 0) : eval x (rem F u) = eval x u := by
  have hc (v : IPoly) : eval x (cancel F v) = eval x v := by
    unfold cancel
    split
    · simp [eval_shift, hF]
    · rfl
  have hf (n : ℕ) : eval x ((cancel F)^[n] (trim u)) = eval x u := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', hc, ih]
  exact hf u.length

theorem eval_mulRed (p : ℕ) (F u v : IPoly) (hp : (p : R) = 0) (hF : eval x F = 0) :
    eval x (mulRed p F u v) = eval x u * eval x v := by
  rw [mulRed, eval_red _ _ _ hp, eval_rem _ _ _ hF, eval_mul]

theorem eval_powRed (p : ℕ) (F u : IPoly) (n : ℕ) (hp : (p : R) = 0) (hF : eval x F = 0) :
    eval x (powRed p F u n) = eval x u ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [powRed]
    split
    · simp [eval, *]
    · rename_i hn
      have hlt : n/2 < n := by omega
      split <;> simp only [eval_mulRed x p F _ _ hp hF, ih _ hlt]
      · rename_i he
        rw [← pow_add]
        congr 1
        omega
      · rename_i he
        rw [← pow_add, ← pow_succ]
        congr 1
        omega

end IPoly
end Seven.Descent



