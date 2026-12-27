import Tower.PairingScalars
import Tower.PairingIntersection

/-! Evaluation on pairs of affine points and the prescribed base-point
corrections, including direct reciprocity for the two quadratic supports. -/
namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford
noncomputable section

section Field
variable {K : Type*} [Field K]

/-- Norm of a linear residue in a monic quadratic with coefficients (a,b). -/
def linearNorm (a b s t : K) : K := s^2 - a*s*t + b*t^2

theorem norm_on_roots (a b s t x y : K) (htr : x+y = -a) (hn : x*y = b) :
    (s+t*x)*(s+t*y) = linearNorm a b s t := by
  unfold linearNorm
  linear_combination s*t*htr+t^2*hn

/-- Polar decomposition of the numerator of K₊ on the two points of Q. -/
theorem polarized_norm (α β a b l0 l1 v0 v1 : K) :
    linearNorm a b (β*v0-α*l0) (β*v1-α*l1) =
      β^2*linearNorm a b v0 v1 + α^2*linearNorm a b l0 l1 -
      (α*β)*(linearNorm a b (l0+v0) (l1+v1) -
        linearNorm a b l0 l1 - linearNorm a b v0 v1) := by
  unfold linearNorm
  ring

/-- The finite numerator, the two evaluations of the denominator and the
subtraction of twice the branch point at zero. -/
theorem corrected_evaluation
    (a b l0 l1 v0 v1 x y α β u v u0 h0 : K)
    (htr : x+y = -a) (hn : x*y = b) :
    ((β*(v0+v1*x)-α*(l0+l1*x))/u) *
    ((β*(v0+v1*y)-α*(l0+l1*y))/v) / ((-α*h0/u0)^2) =
      linearNorm a b (β*v0-α*l0) (β*v1-α*l1) /
        (α^2*h0^2*(u*v/u0^2)) := by
  rw [div_mul_div_comm]
  have num (q : K) :
      β*(v0+v1*q)-α*(l0+l1*q) = (β*v0-α*l0)+(β*v1-α*l1)*q := by ring
  rw [num x,num y,norm_on_roots _ _ _ _ _ _ htr hn,div_div,div_pow,mul_pow,neg_sq]
  congr 1
  simp only [div_eq_mul_inv]
  ring

/-- Evaluate the local principal function on the two points of the right
graph and subtract its value twice at the zero branch. The two linear
residues are the reductions of the tangency cubic and the right ordinate
modulo the right abscissa. -/
theorem trace_numerator_from_points
    (a b l0 l1 v0 v1 x y α β u v u0 h0 k0 k1 : K)
    (htr : x+y = -a) (hn : x*y = b)
    (hden : α^2*h0^2*(u*v/u0^2) ≠ 0)
    (hk0 : k0*(α^2*h0^2*(u*v/u0^2)) =
      β^2*linearNorm a b v0 v1 + α^2*linearNorm a b l0 l1)
    (hk1 : k1*(α^2*h0^2*(u*v/u0^2)) =
      linearNorm a b l0 l1 + linearNorm a b v0 v1 - linearNorm a b (l0+v0) (l1+v1)) :
    ((β*(v0+v1*x)-α*(l0+l1*x))/u) *
      ((β*(v0+v1*y)-α*(l0+l1*y))/v) / ((-α*h0/u0)^2) = k0+(α*β)*k1 := by
  rw [corrected_evaluation _ _ _ _ _ _ _ _ _ _ _ _ _ _ htr hn,
    polarized_norm]
  apply (div_eq_iff hden).2
  linear_combination -hk0 - α*β*hk1

theorem corrected_conjugate_evaluation (α M N u v u0 h0 : K) (hα : α ≠ 0) :
    ((-α*M/u)*(-α*N/v))/((-α*h0/u0)^2) =
      (M*N)/(h0^2*(u*v/u0^2)) := by
  have he : (-α*M)*(-α*N) = α^2*(M*N) := by ring
  rw [div_mul_div_comm,div_pow,div_div,mul_pow,neg_sq,he]
  have he' : u*v*(α^2*h0^2/u0^2) = α^2*(h0^2*(u*v/u0^2)) := by
    simp only [div_eq_mul_inv]
    ring
  rw [he',mul_div_mul_left _ _ (pow_ne_zero _ hα)]

/-- For the conjugated ordinate, the square at the branch point and the
second cup's reciprocal evaluate in the same normalization. -/
theorem conjugate_numerator_from_points
    (α M N u v u0 h0 R z : K) (hα : α ≠ 0) :
    (((-α*M/u)*(-α*N/v))/((-α*h0/u0)^2))/(R*z) =
      (M*N)/(h0^2*(R*(u*v/u0^2))*z) := by
  rw [corrected_conjugate_evaluation _ _ _ _ _ _ _ hα,div_div]
  congr 1
  ring

/-- Weil reciprocity for the two explicit types of functions. The zeros of
both quadratics are recorded with multiplicity. The pole at infinity of
the first function is corrected by the value 1 of the second there. -/
theorem quadratic_reciprocity (p₁ p₂ q₁ q₂ : K)
    (h₁ : p₁ ≠ 0) (h₂ : p₂ ≠ 0) :
    (((q₁-p₁)*(q₁-p₂))*((q₂-p₁)*(q₂-p₂)))/(p₁*p₂)^2 =
       (((p₁-q₁)*(p₁-q₂))/p₁^2)*(((p₂-q₁)*(p₂-q₂))/p₂^2) := by
  field_simp
  ring

/-- In the odd-degree infinity chart, the two rational functions have
regular representatives of value one after the indicated pole removal. -/
theorem corrected_at_infinity (t a b : K) :
    (1+a*t+b*t^2 : K) = 1 + t*(a+b*t) := by ring

end Field

section Cases

def xi19 : QPoly := [-6,-84/5,8/5,-14/5]
def xi79 : QPoly := [0,-6,1,-1]
def eta19 : QPoly := [1,0,-1,1]
def eta79 : QPoly := [10,23,-17]

/-- Direct squareclass representatives of all four inputs in the quartic
root algebra. The last two are the unmodified nonmarked labels. -/
theorem quartic_labels {K : Type*} [Field K] [Algebra ℚ K]
    (z : K) (hz : QPoly.eval z F = 0) :
    let θ := QPoly.eval z thetaF
    QPoly.eval θ P1.U = QPoly.eval z eta19 * QPoly.eval z xi19 ^ 2 ∧
    QPoly.eval θ P2.U = QPoly.eval z eta79 * QPoly.eval z xi79 ^ 2 ∧
    QPoly.eval θ P3.U = θ^2-22*θ-11 ∧
    QPoly.eval θ P4.U = θ^2-30*θ-3 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [QPoly.eval_comp,QPoly.eval_mul,QPoly.eval_pow] using
      (ModEq.sound (D:=F) (p:=QPoly.comp P1.U thetaF)
        (q:=QPoly.mul eta19 (QPoly.pow xi19 2)) (by decide +kernel) z hz)
  · simpa only [QPoly.eval_comp,QPoly.eval_mul,QPoly.eval_pow] using
      (ModEq.sound (D:=F) (p:=QPoly.comp P2.U thetaF)
        (q:=QPoly.mul eta79 (QPoly.pow xi79 2)) (by decide +kernel) z hz)
  · norm_num [P3,QPoly.eval]
    ring
  · norm_num [P4,QPoly.eval]
    ring

theorem twist_parameters :
    -(1027:ℚ)*(1/13) = -79 ∧ -(19:ℚ)*(79/19) = -79 ∧
    (∀ s : ℚ, -19*(-79*s) = 1501*s ∧ -1027*(-247*s)/13^2 = 1501*s) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro s
  constructor <;> ring

end Cases

#print axioms corrected_evaluation
#print axioms trace_numerator_from_points
#print axioms conjugate_numerator_from_points
#print axioms corrected_conjugate_evaluation
#print axioms quadratic_reciprocity
#print axioms quartic_labels
end
end Seven.Tower.Pairing
