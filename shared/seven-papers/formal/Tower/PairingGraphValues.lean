import Tower.PairingCups
import Tower.PairingGraphs

namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford
noncomputable section

variable {K : Type*} [Field K]

theorem quadratic_natDegree (a b : K) : (quadratic a b).natDegree = 2 := by
  unfold quadratic
  compute_degree!

theorem quadratic_resultant_swap (a b c d : K) :
    (quadratic a b).resultant (quadratic c d) = (quadratic c d).resultant (quadratic a b) := by
  simp only [quadratic_natDegree]
  rw [Polynomial.resultant_comm]
  norm_num

theorem quadratic_resultant_points (a b x y : K) (hxy : x+y = -a) (hprod : x*y = b)
    (P : K[X]) : (quadratic a b).resultant P = P.eval x * P.eval y := by
  have h : quadratic a b = (X-C x)*(X-C y) := by
    have hsum : C x+C y = -C a := by rw [← map_add,hxy,map_neg]
    have hmul : C x*C y = C b := by rw [← map_mul,hprod]
    unfold quadratic
    linear_combination X*hsum-hmul
  rw [quadratic_natDegree,h,← show (X-C x).natDegree+(X-C y).natDegree = 2 by simp]
  rw [resultant_mul_left _ _ P P.natDegree le_rfl]
  simp [resultant_X_sub_C_left]

theorem exists_quadratic_points [IsAlgClosed K] [CharZero K] (a b : K) :
    ∃ x y : K, x+y = -a ∧ x*y = b := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (a^2-4*b) (by decide : 0 < 2)
  refine ⟨(-a+w)/2,(-a-w)/2,by ring,?_⟩
  linear_combination -hw/4

/-- Evaluation of `(Y-H)/V` on a degree-two graph, with twice the
zero branch point subtracted. The right ordinate is the polynomial J. -/
def graphEvalZero (U J H V : K[X]) : K :=
  (U.resultant (J-H) / U.resultant V) / ((-H.eval 0/V.eval 0)^2)

/-- Evaluation of `Q/X²` on a degree-two graph based at infinity.
The value of this function at infinity is 1 for monic quadratic Q. -/
def graphEvalInfinity (Q W : K[X]) : K := W.resultant Q / (W.eval 0)^2

theorem graphEvalZero_points (a b x y : K) (hxy : x+y = -a) (hprod : x*y = b)
    (J H V : K[X]) :
    graphEvalZero (quadratic a b) J H V =
      ((J.eval x-H.eval x)/V.eval x) * ((J.eval y-H.eval y)/V.eval y) /
        ((-H.eval 0/V.eval 0)^2) := by
  rw [graphEvalZero,quadratic_resultant_points a b x y hxy hprod,
    quadratic_resultant_points a b x y hxy hprod]
  simp only [eval_sub,div_mul_div_comm]

theorem graphEvalInfinity_points (a b x y : K) (hxy : x+y = -a) (hprod : x*y = b)
    (Q : K[X]) :
    graphEvalInfinity Q (quadratic a b) = (Q.eval x * Q.eval y)/b^2 := by
  rw [graphEvalInfinity,quadratic_resultant_points a b x y hxy hprod]
  simp [quadratic]

theorem graphEvalZero_quadratic (a b c d : K) (J H : K[X]) :
    graphEvalZero (quadratic a b) J H (quadratic c d) =
      (quadratic a b).resultant (J-H) /
        (H.eval 0 ^ 2 * graphEvalInfinity (quadratic a b) (quadratic c d)) := by
  rw [graphEvalZero,graphEvalInfinity,quadratic_resultant_swap a b c d,div_div,div_pow,neg_sq]
  congr 1
  simp only [div_eq_mul_inv]
  ring

variable [IsAlgClosed K] [CharZero K]

theorem quadratic_resultant_scaled_difference (a b e w : K) (H J : K[X]) :
    (quadratic a b).resultant (C w*J-C e*H) =
      w^2*(quadratic a b).resultant J + e^2*(quadratic a b).resultant H +
        (e*w)*((quadratic a b).resultant H + (quadratic a b).resultant J -
          (quadratic a b).resultant (H+J)) := by
  obtain ⟨x,y,hxy,hprod⟩ := exists_quadratic_points a b
  simp only [quadratic_resultant_points a b x y hxy hprod,eval_sub,eval_mul,Polynomial.eval_C,eval_add]
  ring

/-- Evaluation at the nontrivial pair of a common-character place. The
denominator W' may be either the half abscissa or the conjugate factor.
The two graph evaluations in the denominator use the same branch
normalization. -/
theorem graphEval_conjugate (a b c d c' d' e r z : K) (H J : K[X]) (he : e ≠ 0) :
    let Q := quadratic a b
    let W := quadratic c d
    let W' := quadratic c' d'
    graphEvalZero Q (-(C (e*r)*J)) (C e*H) W' / (graphEvalInfinity Q W*z) =
      Q.resultant (H+C r*J) /
        (H.eval 0 ^ 2 * (graphEvalInfinity Q W * graphEvalInfinity Q W') * z) := by
  dsimp only
  obtain ⟨x,y,hxy,hxy'⟩ := exists_quadratic_points a b
  have hAt (t : K) :
      (-(C (e*r)*J)).eval t - (C e*H).eval t = -e*(H.eval t + r*J.eval t) := by
    simp only [eval_neg,eval_mul,Polynomial.eval_C]
    ring
  rw [graphEvalZero_points _ _ _ _ hxy hxy',hAt x,hAt y,
    eval_mul,Polynomial.eval_C,← neg_mul e (H.eval 0),
    conjugate_numerator_from_points _ _ _ _ _ _ _ _ _ he]
  have hW' : graphEvalInfinity (quadratic a b) (quadratic c' d') =
      (quadratic c' d').eval x*(quadratic c' d').eval y/((quadratic c' d').eval 0)^2 := by
    rw [graphEvalInfinity,quadratic_resultant_swap c' d' a b,
      quadratic_resultant_points a b x y hxy hxy']
  rw [hW']
  rw [quadratic_resultant_points a b x y hxy hxy']
  simp only [eval_add,eval_mul,Polynomial.eval_C]

section Scalar
variable [Algebra ℚ K]

theorem half_abscissa_eq (P : ScalarInput) (m : K) :
    halfAbscissa P m = quadratic (QPoly.eval m P.wLinear) (QPoly.eval m P.wConstant) := by
  unfold halfAbscissa BPoly.specialize
  rw [eval_wExpression,Mumford.eval_C,Mumford.eval_C]
  unfold quadratic
  ring

theorem other_abscissa_eq (P : ScalarInput) (m : K) :
    BPoly.specialize m P.otherU =
      quadratic (algebraMap ℚ K P.otherLinear) (algebraMap ℚ K P.otherConstant) := by
  simp [ScalarInput.otherU,specialize_lift,qpol,QPoly.eval,Polynomial.algebraMap_eq,quadratic]
  ring

theorem evaluate_specialize_zero (m : K) (P : BPoly) :
    (BPoly.specialize m P).eval 0 = QPoly.eval m (P.headD []) := by
  cases P with
  | nil => simp
  | cons P Ps => rw [BPoly.specialize_cons]; simp

theorem half_eval_infinity {P : ScalarInput} {T : ScalarData} {m : K}
    (h : ScalarRelations P T m) :
    graphEvalInfinity (BPoly.specialize m P.otherU) (halfAbscissa P m) = QPoly.eval m T.T := by
  rw [graphEvalInfinity,half_abscissa_eq]
  change normW P m / (Polynomial.eval 0 (quadratic _ _))^2 = _
  simp only [quadratic,eval_add,eval_mul,eval_pow,eval_X,Polynomial.eval_C,zero_pow (by decide : 2 ≠ 0),
    zero_add,mul_zero]
  exact (div_eq_iff h.wUnit.ne_zero).2 h.tFormula.symm

/-- Both finite supports of the evaluations avoid the denominator and its
zero-branch correction. Nonvanishing uses the same scalar certificate
as the numerical row. -/
theorem half_eval_domain {P : ScalarInput} {T : ScalarData} {m e : K}
    (h : ScalarRelations P T m) (he : e ≠ 0) :
    let W := halfAbscissa P m
    let Q := BPoly.specialize m P.otherU
    W.eval 0 ≠ 0 ∧ (halfOrdinate P m e).eval 0 ≠ 0 ∧ Q.resultant W ≠ 0 := by
  dsimp only
  have hw : QPoly.eval m P.wConstant ≠ 0 := fun h0 => h.wUnit.ne_zero (by rw [h0,zero_pow (by decide)])
  have hh : QPoly.eval m P.h0 ≠ 0 := by
    intro h0
    apply h.denUnit.ne_zero
    simp [ScalarInput.den,h0]
  refine ⟨?_,?_,?_⟩
  · rw [half_abscissa_eq]
    simpa [quadratic] using hw
  · rw [halfOrdinate,eval_mul,Polynomial.eval_C,evaluate_specialize_zero]
    exact mul_ne_zero he hh
  · rw [half_abscissa_eq,other_abscissa_eq,quadratic_resultant_swap,
      ← other_abscissa_eq P m,← half_abscissa_eq P m]
    intro h0
    have heq := half_eval_infinity h
    rw [graphEvalInfinity,h0,zero_div] at heq
    exact h.tUnit.ne_zero heq.symm

/-- Main finite numerator identity, with the optional common multiplier
of both radicands. This is a calculation of the value of the actual
quotient `(Y-e h)/W`, with its branch-point correction. -/
theorem half_eval_zero {P : ScalarInput} {T : ScalarData} {m e w c : K}
    (h : ScalarRelations P T m) (hc : c ≠ 0)
    (he : e^2 = c*algebraMap ℚ K P.a) (hw : w^2 = c*algebraMap ℚ K P.b) :
    graphEvalZero (BPoly.specialize m P.otherU) (C w*BPoly.specialize m P.otherV)
      (halfOrdinate P m e) (halfAbscissa P m) =
      QPoly.eval m T.k0 + (e*w/c)*QPoly.eval m T.k1 := by
  let J := BPoly.specialize m P.otherV
  let H := BPoly.specialize m P.h
  have hd : (e * QPoly.eval m P.h0)^2 * QPoly.eval m T.T =
      c*QPoly.eval m (P.den T) := by
    rw [mul_pow,he]
    simp only [ScalarInput.den,QPoly.eval_mul,QPoly.eval_pow,QPoly.eval_singleton]
    ring
  have hd' := mul_ne_zero hc h.denUnit.ne_zero
  have hg := half_eval_infinity h
  have hh := graphEvalZero_quadratic (algebraMap ℚ K P.otherLinear) (algebraMap ℚ K P.otherConstant)
    (QPoly.eval m P.wLinear) (QPoly.eval m P.wConstant) (C w*J) (C e*H)
  rw [← other_abscissa_eq P m,← half_abscissa_eq P m,hg] at hh
  change graphEvalZero _ (C w*J) (C e*H) _ = _
  rw [hh]
  have hval : H.eval 0 = QPoly.eval m P.h0 := evaluate_specialize_zero m P.h
  rw [eval_mul,Polynomial.eval_C,hval,hd,other_abscissa_eq,quadratic_resultant_scaled_difference]
  have hsum : H+J = BPoly.specialize m (BPoly.add P.h P.otherV) := by
    exact (BPoly.eval_add ..).symm
  rw [hsum]
  change (w^2*normU P m P.otherV + e^2*normU P m P.h +
    e*w*(normU P m P.h+normU P m P.otherV-normU P m (BPoly.add P.h P.otherV))) /
    (c*QPoly.eval m (P.den T)) = _
  rw [div_eq_iff hd',hw,he,← h.k1Formula]
  have h0 := h.k0Formula
  have hdiv := div_mul_cancel₀ (e*w) hc
  linear_combination -c*h0 - QPoly.eval m T.k1*QPoly.eval m (P.den T)*hdiv

end Scalar

#print axioms graphEvalZero_points
#print axioms graphEvalInfinity_points
#print axioms half_eval_zero
#print axioms half_eval_domain
end
end Seven.Tower.Pairing
