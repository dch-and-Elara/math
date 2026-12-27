import Tower.UniformRows
import Mathlib.RingTheory.Henselian

namespace Seven.Tower.Uniform
open Polynomial
noncomputable section

variable {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal] [HenselianRing R I]

/-- In the marked quadratic ring take x = r + πt. The choice of t makes
the normalized curve right hand side congruent to one. -/
theorem conjugate_point {π r r' s : R} (Q : R[X])
    (hπ : π ∈ I) (h2 : (2 : R) ∉ I)
    (simple : Ideal.Quotient.mk I (s*r*(r-r')*Q.eval r) ≠ 0) :
    ∃ t u : R, let x := r+π*t
      Ideal.Quotient.mk I t ≠ 0 ∧ Ideal.Quotient.mk I u = 1 ∧
      u^2 = s*x*t*(x-r')*Q.eval x ∧
      (π*u)^2 = (π*s)*x*(x-r)*(x-r')*Q.eval x := by
  let q := Ideal.Quotient.mk I
  let _ := Ideal.Quotient.field I
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective ((q (s*r*(r-r')*Q.eval r))⁻¹)
  let x := r+π*t
  have qπ : q π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπ
  have qx : q x = q r := by simp [x,map_add,map_mul,qπ]
  let A := s*x*t*(x-r')*Q.eval x
  have hQ : q (Q.eval x) = q (Q.eval r) := by
    rw [← eval₂_at_apply,← eval₂_at_apply,qx]
  have hA : q A = 1 := by
    calc
      q A = q (s*r*(r-r')*Q.eval r) * q t := by
        simp only [A,map_mul,map_sub,hQ,qx]
        ring
      _ = 1 := by rw [ht,mul_inv_cancel₀ simple]
  let P := X^2 - C A
  have hP : P.eval 1 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (P.eval 1) = 0
    simp [P,hA]
  have hder : IsUnit (q (P.derivative.eval 1)) := by
    have ht : q 2 ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp h2
    simpa [P,derivative_X_pow,one_add_one_eq_two] using isUnit_iff_ne_zero.mpr ht
  obtain ⟨u,hu,huI⟩ := HenselianRing.exists_isRoot hP hder
  have hu' : u^2 = A := by simpa [P,IsRoot.def,sub_eq_zero] using hu
  have hqu : q u = 1 := by
    simpa only [map_one] using Ideal.Quotient.eq.mpr huI
  have hxt : x-r = π*t := by dsimp [x]; ring
  refine ⟨t,u,ht.trans_ne (inv_ne_zero simple),hqu,hu',?_⟩
  change (π*u)^2 = (π*s)*x*(x-r)*(x-r')*Q.eval x
  rw [mul_pow,hu',hxt]
  dsimp [A]
  ring

/- The normalized norm of the trace has trivial residue character.
   The conjugate factors have identical characters, since residue
   Frobenius preserves squares. -/
lemma trace_characters {F : Type*} [Field F] (χ : Fˣ →* Sign)
    (s r t h q u : Fˣ) (hs : χ s = 1) (hr : χ r = 1)
    (eq : u^2 = s*r*t*h*q) :
    χ (t*h) = χ q := by
  have kill (a : Sign) : a*a = 1 := by
    rw [← tok_read a,← tok_xor,Bool.xor_self,tok_false]
  have e := congrArg χ eq
  rw [map_pow,sq,kill,map_mul,map_mul,map_mul,map_mul,hs,hr,one_mul,one_mul,
    ← map_mul χ t h] at e
  calc
    χ (t*h) = (χ (t*h)*χ q)*χ q := by rw [mul_assoc,kill,mul_one]
    _ = χ q := by rw [← e,one_mul]

lemma trace_norm_coordinates {F : Type*} [Field F] (χ : Fˣ →* Sign)
    (σ : Fˣ →* Fˣ) (invariant : ∀ z, χ (σ z) = χ z)
    (s r t h c d u : Fˣ) (hs : χ s = 1) (hr : χ r = 1)
    (eq : u^2 = s*r*t*h*(c*d)) :
    (coord true (readBit (χ (t*σ h))), coord false (readBit (χ (c*σ d)))) =
      traceCoord (readBit (χ (t*h))) := by
  have h := trace_characters χ s r t h (c*d) u hs hr eq
  simp [traceCoord,map_mul,invariant] at h ⊢
  simpa only [read_mul] using congrArg readBit h.symm

#print axioms conjugate_point
#print axioms trace_norm_coordinates
end
end Seven.Tower.Uniform
