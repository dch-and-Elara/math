import Mumford.Half
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

open Polynomial
open scoped Polynomial

namespace Seven.Mumford

section Resultants
variable {R : Type*} [CommRing R]

noncomputable def quadratic (a b : R) : R[X] := X^2 + C a * X + C b

noncomputable def linear (s t : R) : R[X] := C s + C t * X

private theorem quadratic_coeff_two (a b : R) : (quadratic a b).coeff 2 = 1 := by
  simp [quadratic]

private theorem quadratic_degree_le (a b : R) : (quadratic a b).natDegree ≤ 2 := by
  unfold quadratic
  compute_degree

private theorem linear_degree_le (s t : R) : (linear s t).natDegree ≤ 1 := by
  unfold linear
  compute_degree

private theorem quadratic_resultant_linear (a b s t : R) :
    (quadratic a b).resultant (linear s t) 2 1 = s^2 - a*s*t + b*t^2 := by
  have he : (quadratic a b).sylvester (linear s t) 2 1 =
      !![s, 0, b; t, s, a; 0, t, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Polynomial.sylvester, Fin.addCases, quadratic, linear, coeff_C_mul, coeff_C, coeff_X]
  rw [resultant, he, Matrix.det_fin_three]
  simp
  ring

theorem quadratic_resultant_of_remainder (a b s t : R) (p : R[X])
    (h : quadratic a b ∣ p - linear s t) :
    (quadratic a b).resultant p = s^2 - a*s*t + b*t^2 := by
  nontriviality R
  obtain ⟨q, hq⟩ := h
  have hp : p = linear s t + quadratic a b * q := by
    linear_combination hq
  have hdeg : (quadratic a b).natDegree = 2 := by
    refine le_antisymm (quadratic_degree_le a b) ?_
    by_contra! hh
    have hzero := coeff_eq_zero_of_natDegree_lt hh
    rw [quadratic_coeff_two] at hzero
    exact one_ne_zero hzero
  let N := max p.natDegree (max 1 (q.natDegree + 2))
  have hpN : p.natDegree ≤ N := le_max_left _ _
  have h1N : 1 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hqN : q.natDegree + 2 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  calc
    (quadratic a b).resultant p = (quadratic a b).resultant p 2 N := by
      rw [hdeg, ← Nat.add_sub_of_le hpN,
        resultant_add_right_deg _ _ _ _ _ (le_refl p.natDegree), quadratic_coeff_two, one_pow, one_mul]
    _ = (quadratic a b).resultant (linear s t) 2 N := by
      conv_lhs => rw [hp]
      exact resultant_add_mul_right _ _ _ _ _ hqN (quadratic_degree_le a b)
    _ = (quadratic a b).resultant (linear s t) 2 1 := by
      rw [← Nat.add_sub_of_le h1N, resultant_add_right_deg _ _ _ _ _ (linear_degree_le s t),
        quadratic_coeff_two, one_pow, one_mul]
    _ = _ := quadratic_resultant_linear _ _ _ _

end Resultants

namespace BPoly

variable {R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def specialize (m : R) (p : BPoly) : R[X] :=
  eval (C m) Polynomial.X p

@[simp] theorem specialize_nil (m : R) : specialize m [] = 0 := rfl

theorem specialize_cons (m : R) (c : QPoly) (p : BPoly) :
    specialize m (c :: p) = C (QPoly.eval m c) + Polynomial.X * specialize m p := by
  simp only [specialize, eval, eval_C]

theorem quadratic_remainder_dvd (m : R) (a b : QPoly) (p : BPoly) :
    quadratic (QPoly.eval m a) (QPoly.eval m b) ∣
      specialize m p - linear (QPoly.eval m (remQuadratic a b p).1)
        (QPoly.eval m (remQuadratic a b p).2) := by
  induction p with
  | nil => simp [remQuadratic, linear]
  | cons c p ih =>
    let s := QPoly.eval m (remQuadratic a b p).1
    let t := QPoly.eval m (remQuadratic a b p).2
    have he :
        specialize m (c :: p) - linear (QPoly.eval m (remQuadratic a b (c :: p)).1)
            (QPoly.eval m (remQuadratic a b (c :: p)).2) =
        Polynomial.X * (specialize m p - linear s t) + quadratic (QPoly.eval m a) (QPoly.eval m b) * C t := by
      rw [specialize_cons]
      change C (QPoly.eval m c) + Polynomial.X * specialize m p -
        linear (QPoly.eval m (QPoly.sub c (QPoly.mul b (remQuadratic a b p).2)))
          (QPoly.eval m (QPoly.sub (remQuadratic a b p).1 (QPoly.mul a (remQuadratic a b p).2))) = _
      simp only [linear, quadratic, QPoly.eval_sub, QPoly.eval_mul, map_sub, map_mul, s, t]
      ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

/-- The Horner norm computes the actual Sylvester resultant, also in a quotient algebra. -/
theorem eval_quadNorm_resultant (m : R) (a b : QPoly) (p : BPoly) :
    QPoly.eval m (quadNorm a b p) =
      (quadratic (QPoly.eval m a) (QPoly.eval m b)).resultant (specialize m p) := by
  rw [quadratic_resultant_of_remainder _ _ _ _ _ (quadratic_remainder_dvd m a b p)]
  simp [quadNorm, mul_assoc]

end BPoly
end Seven.Mumford

