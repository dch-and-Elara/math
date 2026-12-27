import Tower.PairingPicard
import Tower.PairingGoodPlaces

namespace Seven.Tower.Pairing
open Seven.Mumford Polynomial
noncomputable section

variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

def qpol (p : QPoly) : K[X] := QPoly.eval X p

theorem aeval_qpol {E : Type*} [Field E] [Algebra ℚ E] [Algebra K E]
    [IsScalarTower ℚ K E] (p : QPoly) (x : E) :
    aeval (R:=K) x (qpol (K:=K) p) = QPoly.eval x p := by
  let i : K[X] →ₐ[ℚ] E := (aeval (R:=K) x).restrictScalars ℚ
  change i (QPoly.eval X p) = QPoly.eval x p
  induction p with
  | nil => simp
  | cons a p ih => simp only [QPoly.eval,map_add,map_mul,AlgHom.commutes,ih,i,
      AlgHom.restrictScalars_apply,aeval_X]

theorem specialize_lift (m : K) (p : QPoly) : BPoly.specialize m (BPoly.lift p) = qpol p := by
  exact BPoly.eval_lift _ _ _

theorem qpol_f : qpol f = (curveF (X : K[X])) := by
  simp [qpol, f, H1, QPoly.eval, curveF, map_ofNat]
  ring

theorem neighbor_eq (d : K) : neighborPolynomial d = C d * qpol f := by
  rw [qpol_f]
  rfl

theorem neighbor_separable (d : K) (hd : d ≠ 0) : (neighborPolynomial d).Separable := by
  let A : K[X] := -70964425*X^3+3403483935*X^2-33842726235*X+107991820773
  let B : K[X] := 14192885*X^4-851011407*X^3+11292173823*X^2-54221105637*X+2072936448
  let n : K := 2^15*3^7*11^2*71
  have hn : n ≠ 0 := by dsimp [n]; norm_num
  have hb : A * qpol f + B * derivative (qpol f) = C n := by
    rw [qpol_f]
    have hD : derivative (curveF (X : K[X])) = curveDeriv X := by
      simp [curveF, curveDeriv, derivative_mul, derivative_pow, map_ofNat]
      ring
    rw [hD]
    simpa [A, B, n, map_ofNat] using (curve_bezout (X : K[X]))
  refine ⟨C ((d*n)⁻¹) * A, C ((d*n)⁻¹) * B, ?_⟩
  rw [neighbor_eq, derivative_C_mul]
  calc
    _ = C ((d*n)⁻¹) * C d * (A * qpol f + B * derivative (qpol f)) := by ring
    _ = 1 := by rw [hb, ← map_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hd hn), map_one]

omit [Algebra ℚ K] in
private theorem coprime_of_resultant {U V : K[X]} (hU : U.Monic) (h : U.resultant V ≠ 0) :
    IsCoprime U V :=
  (isUnit_resultant_iff_isCoprime hU).mp (isUnit_iff_ne_zero.mpr h)

omit [Algebra ℚ K] in
theorem quadratic_monic (a b : K) : (quadratic a b).Monic := by
  rw [quadratic,add_assoc]
  apply monic_X_pow_add
  compute_degree!

private theorem coprime_ordinate {U H F T : K[X]} {d : K}
    (hd : d ≠ 0) (hF : IsCoprime U F) (h : C d * F - H^2 = U*T) :
    IsCoprime U (2*H) := by
  obtain ⟨a,b,hab⟩ := hF
  have hd' : C d⁻¹ * C d = (1 : K[X]) := by rw [← map_mul,inv_mul_cancel₀ hd,map_one]
  have h2 : (2 : K[X]) * C (2⁻¹ : K) = 1 := by
    rw [← map_ofNat C, ← map_mul, mul_inv_cancel₀ (by norm_num : (2 : K) ≠ 0), map_one]
  refine ⟨a+b*C d⁻¹*T, b*C d⁻¹*H*C (2⁻¹ : K), ?_⟩
  calc
    _ = a*U + b*(C d⁻¹*(U*T+H^2*((2 : K[X])*C (2⁻¹ : K)))) := by ring
    _ = 1 := by rw [h2,mul_one,← h,sub_add_cancel,← mul_assoc (C d⁻¹),hd',one_mul,hab]

/-- Scheme-theoretic half relation on the target curve and the matching
principal product with the opposite half. -/
theorem graph_of_half_polynomial {d e m : K} {P : ScalarInput}
    (hd : d ≠ 0) (he : d = -(algebraMap ℚ K P.P.A)*e^2) (hne : e*m ≠ 0)
    (hh : (BPoly.specialize m P.h)^2 + C (algebraMap ℚ K P.P.A)*qpol f =
      C (m^2) * qpol P.P.U * (BPoly.specialize m (wExpression P.wLinear P.wConstant))^2)
    (hU : (quadratic (QPoly.eval m P.wLinear) (QPoly.eval m P.wConstant)).resultant
      (qpol P.P.U) ≠ 0)
    (hF : (quadratic (QPoly.eval m P.wLinear) (QPoly.eval m P.wConstant)).resultant
      (qpol f) ≠ 0) :
    let U := qpol (K:=K) P.P.U
    let W := BPoly.specialize m (wExpression P.wLinear P.wConstant)
    let H := C e * BPoly.specialize m P.h
    curveGraph d U H * curveGraph d W H ^ 2 = Ideal.span {coordY d - coordC d H} ∧
    curveGraph d W H * curveGraph d W (-H) = Ideal.span {coordC d W} := by
  dsimp only
  let W := BPoly.specialize m (wExpression P.wLinear P.wConstant)
  let H := C e * BPoly.specialize m P.h
  let U : K[X] := qpol P.P.U
  have hW : W = quadratic (QPoly.eval m P.wLinear) (QPoly.eval m P.wConstant) := by
    change BPoly.eval (C m) X _ = _
    rw [eval_wExpression,Mumford.eval_C,Mumford.eval_C]
    unfold quadratic
    ring
  let c := Units.mk0 (-(e*m)^2) (neg_ne_zero.mpr (pow_ne_zero 2 hne))
  have h : neighborPolynomial d - H^2 = C (c : K)*U*W^2 := by
    rw [neighbor_eq,he]
    change C (-(algebraMap ℚ K P.P.A)*e^2)*qpol f - (C e*BPoly.specialize m P.h)^2 =
      C (-(e*m)^2)*qpol P.P.U*W^2
    simp only [map_mul,map_pow,map_neg] at hh ⊢
    linear_combination -(C e)^2*hh
  have hcU : IsCoprime W U := by rw [hW]; exact coprime_of_resultant (quadratic_monic _ _) hU
  have hcF : IsCoprime W (qpol f) := by rw [hW]; exact coprime_of_resultant (quadratic_monic _ _) hF
  have factored : neighborPolynomial d - H^2 = W*(C (c:K)*U*W) := by rw [h]; ring
  have hcH := coprime_ordinate hd hcF (by simpa only [neighbor_eq] using factored)
  exact ⟨curveGraph_half d U W H c h hcU.symm hcH,
    curveGraph_opposite d W H ⟨_,factored⟩ hcH⟩

def halfAbscissa (P : ScalarInput) (m : K) : K[X] :=
  BPoly.specialize m (wExpression P.wLinear P.wConstant)

def halfOrdinate (P : ScalarInput) (m e : K) : K[X] := C e * BPoly.specialize m P.h

theorem graph_change_ordinate (d : K) (U V H : K[X]) (h : U ∣ H-V) :
    curveGraph d U H = curveGraph d U V := by
  obtain ⟨q,hq⟩ := h
  unfold curveGraph graphIdeal
  let i := coordC d
  let Y := coordY d
  have hd : i H - i V = i U*i q := by rw [← map_sub,hq,map_mul]
  have le (x y r : Neighbor d) (e : x-y = i U*r) :
      Ideal.span ({i U,Y-x} : Set (Neighbor d)) ≤ Ideal.span {i U,Y-y} := by
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact Ideal.subset_span (by simp)
    · have h₁ : Y-y ∈ Ideal.span ({i U,Y-y} : Set (Neighbor d)) := Ideal.subset_span (by simp)
      have h₂ : i U * r ∈ Ideal.span ({i U,Y-y} : Set (Neighbor d)) :=
        Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      have hh : Y-x = (Y-y)-i U*r := by linear_combination -e
      rw [hh]
      exact Ideal.sub_mem _ h₁ h₂
  change Ideal.span ({i U,Y-i H} : Set (Neighbor d)) = Ideal.span {i U,Y-i V}
  apply le_antisymm (le (i H) (i V) (i q) hd) (le (i V) (i H) (-i q) ?_)
  linear_combination -hd

theorem half_source_graph (P : ScalarInput) (d e m : K) :
    curveGraph d (qpol P.P.U) (halfOrdinate P m e) =
      curveGraph d (qpol P.P.U) (C e * qpol P.P.V) := by
  apply graph_change_ordinate
  refine ⟨C e * (C m*X+C (QPoly.eval m P.n)),?_⟩
  rw [halfOrdinate,ScalarInput.h,BPoly.specialize,eval_hExpression,Mumford.eval_C]
  unfold qpol
  ring

private theorem graph_from_support (P : ScalarInput) (q : List BPoly) (d e m : K)
    (hd : d ≠ 0) (he : d = -(algebraMap ℚ K P.P.A)*e^2) (he' : e ≠ 0)
    (hh : (BPoly.specialize m P.h)^2 + C (algebraMap ℚ K P.P.A)*qpol f =
      C (m^2) * qpol P.P.U * halfAbscissa P m ^ 2)
    (h : ∀ p ∈ halfSupports P q, QPoly.eval m p ≠ 0) :
    curveGraph d (qpol P.P.U) (halfOrdinate P m e) *
      curveGraph d (halfAbscissa P m) (halfOrdinate P m e) ^ 2 =
        Ideal.span {coordY d - coordC d (halfOrdinate P m e)} ∧
    curveGraph d (halfAbscissa P m) (halfOrdinate P m e) *
      curveGraph d (halfAbscissa P m) (-halfOrdinate P m e) =
        Ideal.span {coordC d (halfAbscissa P m)} := by
  obtain ⟨hm,_,_,_,hr⟩ := half_chart_of_support P m q h
  have hu := hr (BPoly.lift P.P.U) (by simp)
  have hf := hr (BPoly.lift f) (by simp)
  rw [specialize_lift] at hu hf
  exact graph_of_half_polynomial hd he (mul_ne_zero he' hm) hh hu hf

/-- The slope used at 3 and 85121 for the common-character seed, and at
79, infinity and the auxiliary primes for both positive seeds. -/
theorem graph19 (d e m : K) (hd : d ≠ 0) (he : d = -19*e^2)
    (hm : QPoly.eval m octic19 = 0) :
    curveGraph d (qpol P1.U) (halfOrdinate input19 m e) *
      curveGraph d (halfAbscissa input19 m) (halfOrdinate input19 m e) ^ 2 =
        Ideal.span {coordY d - coordC d (halfOrdinate input19 m e)} ∧
    curveGraph d (halfAbscissa input19 m) (halfOrdinate input19 m e) *
      curveGraph d (halfAbscissa input19 m) (-halfOrdinate input19 m e) =
        Ideal.span {coordC d (halfAbscissa input19 m)} := by
  have he' : e ≠ 0 := by rintro rfl; simp at he; exact hd he
  exact graph_from_support input19 [BPoly.lift P2.U, BPoly.lift P3.U] d e m hd
    (by simpa only [input19,P1,map_ofNat] using he) he'
    (by simpa only [BPoly.specialize,halfAbscissa,qpol,input19,ScalarInput.h,P1,map_pow,
      Polynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply ℚ K K[X]] using
        half19_at_root (C m) X (by rw [Mumford.eval_C,hm,map_zero]))
    (fun p hp => support19_at_root m hm p (List.mem_append_left _ hp))

/-- The slope used at the two odd nonsplit places for the −79 seed. -/
theorem graph1027 (d e m : K) (hd : d ≠ 0) (he : d = -1027*e^2)
    (hm : QPoly.eval m octic1027 = 0) :
    curveGraph d (qpol P2.U) (halfOrdinate input1027 m e) *
      curveGraph d (halfAbscissa input1027 m) (halfOrdinate input1027 m e) ^ 2 =
        Ideal.span {coordY d - coordC d (halfOrdinate input1027 m e)} ∧
    curveGraph d (halfAbscissa input1027 m) (halfOrdinate input1027 m e) *
      curveGraph d (halfAbscissa input1027 m) (-halfOrdinate input1027 m e) =
        Ideal.span {coordC d (halfAbscissa input1027 m)} := by
  have he' : e ≠ 0 := by rintro rfl; simp at he; exact hd he
  exact graph_from_support input1027 [BPoly.lift P4.U] d e m hd
    (by simpa only [input1027,P2,map_ofNat] using he) he'
    (by simpa only [BPoly.specialize,halfAbscissa,qpol,input1027,ScalarInput.h,P2,map_pow,
      Polynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply ℚ K K[X]] using
        half1027_at_root (C m) X (by rw [Mumford.eval_C,hm,map_zero]))
    (fun p hp => support1027_at_root m hm p (List.mem_append_left _ hp))

#print axioms neighbor_separable
#print axioms half_source_graph
#print axioms graph19
#print axioms graph1027

end
end Seven.Tower.Pairing
