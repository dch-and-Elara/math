import Tower.PairingSignedGraphMatches
import Tower.PairingPrincipalFunctions

namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford RationalSites NeighborPicard
noncomputable section

private theorem replace_graph_ordinate {K : Type*} [Field K] (d : K) {U H J D : K[X]}
    (h : H = J + U*D) : curveGraph d U H = curveGraph d U J := by
  let i := coordC d
  let y := coordY d
  change Ideal.span ({i U,y-i H} : Set (Neighbor d)) = Ideal.span ({i U,y-i J} : Set (Neighbor d))
  rw [h,map_add,map_mul,← sub_sub]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases (Set.mem_insert_iff.mp hx) with rfl | hx
    · exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp hx]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · apply Ideal.span_le.mpr
    intro x hx
    rcases (Set.mem_insert_iff.mp hx) with rfl | hx
    · exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp hx,← sub_add_cancel (y-i J) (i U*i D)]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

theorem exceptional_localA_sq (s : PairSeed) (v : Place) :
    (s.localA v)^2 = algebraMap ℚ (LocalClosure v) s.a := by
  rw [s.localA_square,← IsScalarTower.algebraMap_apply ℚ (completion v)]

theorem exceptional_localB_sq (s : PairSeed) (v : Place) :
    (s.localB v)^2 = algebraMap ℚ (LocalClosure v) s.b := by
  rw [PairSeed.localB,s.localB_root,← IsScalarTower.algebraMap_apply ℚ (completion v)]

/-- A conjugate-factor chart in the actual local closure. The polynomial
    identity retains its scalar and the support test works after base change. -/
structure ExceptionalChart (s : PairSeed) (v : Place) where
  W : (LocalClosure v)[X]
  Wbar : (LocalClosure v)[X]
  h : QPoly
  scale : (LocalClosure v)ˣ
  Wmonic : W.Monic
  WbarMonic : Wbar.Monic
  Wdegree : W.natDegree = 2
  WbarDegree : Wbar.natDegree = 2
  equation : neighborPolynomial (algebraMap ℚ (LocalClosure v) s.twist) -
    (C (s.localA v)*qpol h)^2 = C (scale : LocalClosure v)*qpol s.left.U*(W*Wbar)
  graph_left : curveGraph (algebraMap ℚ (LocalClosure v) s.twist) (qpol s.left.U) (C (s.localA v)*qpol h) =
    s.sourceIdeal false (s.localA v)
  support : ∀ {E : Type} [Field E] [Algebra ℚ E] [Algebra (LocalClosure v) E]
    [IsScalarTower ℚ (LocalClosure v) E] (x : E), aeval x (W*Wbar) = 0 →
      QPoly.eval x s.left.U ≠ 0 ∧ QPoly.eval x s.right.U ≠ 0 ∧
      QPoly.eval x h ≠ 0 ∧ aeval x (derivative (W*Wbar)) ≠ 0
  zero : (W*Wbar).eval 0 ≠ 0 ∧ (qpol (K:=LocalClosure v) h).eval 0 ≠ 0
  action : ∀ g : LocalGalois v, W.map (Jacobian.gal v g).toRingEquiv.toRingHom =
    if (s.localBits v g).1 then Wbar else W

private theorem dyadic_derivative_polynomial {K : Type} [Field K] [CharZero K] [Algebra ℚ K] :
    derivative (qpol (K:=K) g2) = qpol (qDerivative g2) := by
  norm_num [qpol,g2,qDerivative,QPoly.eval,Polynomial.algebraMap_eq,derivative_add,derivative_mul]
  have h₁ : (2 : K[X])*C (3986/9) = C (7972/9) := by rw [← map_ofNat C,← map_mul]; norm_num
  have h₂ : (3 : K[X])*C (148/9) = C (148/3) := by rw [← map_ofNat C,← map_mul]; norm_num
  rw [map_ofNat C (n:=4)]
  linear_combination -X*h₁+X^2*h₂

private theorem place71_derivative_polynomial {K : Type} [Field K] [CharZero K] [Algebra ℚ K] :
    derivative (qpol (K:=K) g71) = qpol (qDerivative g71) := by
  norm_num [qpol,g71,qDerivative,QPoly.eval,Polynomial.algebraMap_eq,derivative_add,derivative_mul]
  have h₁ : (2 : K[X])*C (173989/125) = C (347978/125) := by rw [← map_ofNat C,← map_mul]; norm_num
  have h₂ : (3 : K[X])*C (461/25) = C (1383/25) := by rw [← map_ofNat C,← map_mul]; norm_num
  rw [map_ofNat C (n:=4)]
  linear_combination -X*h₁+X^2*h₂

private theorem chart_equation {K : Type} [Field K] [Algebra ℚ K] {a k d e : K}
    {P G H : K[X]} (hd : d = -a*e^2) (h : H^2+C a*qpol f = C k*P*G) :
    neighborPolynomial d-(C e*H)^2 = C (-(e^2*k))*P*G := by
  rw [neighbor_eq,hd]
  simp only [map_mul,map_neg,map_pow] at h ⊢
  linear_combination -(C e)^2*h

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 71) := ⟨by decide⟩
local instance : Fact (∀ r : ℚ_[2], r^2 ≠ 13+0*r) := quadraticTwo
local instance : Fact (∀ r : ℚ_[71], r^2 ≠ 85121+0*r) := quadratic71

set_option maxHeartbeats 1300000 in
def dyadicExceptionalChart (t z : QuadTwo) (ht : star t = t) (hz : star z = -z)
    (hG : dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z) *
      dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z) = qpol (K:=LocalClosure dyadicPlace) g2) :
    ExceptionalChart .minus79 dyadicPlace := by
  let K := LocalClosure dyadicPlace
  let s := PairSeed.minus79
  let e := s.localA dyadicPlace
  let d := algebraMap ℚ K s.twist
  have he : e^2 = (1/13 : K) := by
    simpa [e,s,PairSeed.a,map_div₀,map_ofNat] using exceptional_localA_sq s dyadicPlace
  have hd : d = -1027*e^2 := by rw [he]; norm_num [d,s,PairSeed.twist]
  have hc : -(e^2*(36:K)) ≠ 0 := by rw [he]; norm_num
  refine {
    W := dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z)
    Wbar := dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z)
    h := h2
    scale := Units.mk0 _ hc
    Wmonic := quadratic_monic _ _
    WbarMonic := quadratic_monic _ _
    Wdegree := quadratic_natDegree _ _
    WbarDegree := quadratic_natDegree _ _
    equation := ?_
    graph_left := ?_
    support := ?_
    zero := ?_
    action := dyadic_abscissa_action t z ht hz }
  · change neighborPolynomial d-(C e*qpol h2)^2 = C (-(e^2*36))*qpol P2.U*_
    rw [hG]
    apply chart_equation hd
    have h : QPoly.trim (QPoly.add (QPoly.pow h2 2) (QPoly.scale 1027 f)) =
        QPoly.trim (QPoly.scale 36 (QPoly.mul P2.U g2)) := by decide +kernel
    simpa [qpol,Polynomial.algebraMap_eq,map_ofNat,mul_assoc] using QPoly.eval_eq_of_trim_eq (X : K[X]) h
  · change curveGraph d (qpol P2.U) (C e*qpol h2) = curveGraph d (qpol P2.U) (C (e*algebraMap ℚ K 1)*qpol P2.V)
    apply replace_graph_ordinate (D := C e*qpol [-85/2,-6])
    have h : QPoly.trim h2 = QPoly.trim (QPoly.add P2.V (QPoly.mul P2.U [-85/2,-6])) := by decide +kernel
    have hp : qpol (K:=K) h2 = qpol P2.V + qpol P2.U*qpol [-85/2,-6] := by
      simpa only [qpol,QPoly.eval_add,QPoly.eval_mul] using QPoly.eval_eq_of_trim_eq (X : K[X]) h
    rw [hp,map_one,mul_one]
    ring
  · intro E _ _ _ _ x hx
    rw [hG,aeval_qpol] at hx
    rw [hG,dyadic_derivative_polynomial,aeval_qpol]
    have h := dyadic_support x hx
    exact h.2
  · rw [hG]
    norm_num [qpol,g2,h2,QPoly.eval,Polynomial.algebraMap_eq]

set_option maxHeartbeats 1300000 in
def place71ExceptionalChart (z : Quad71) (hz : star z = -z)
    (hG : place71Abscissa (place71RootMap z) * place71Abscissa (-place71RootMap z) =
      qpol (K:=LocalClosure exceptional71) g71) : ExceptionalChart .common85121 exceptional71 := by
  let K := LocalClosure exceptional71
  let s := PairSeed.common85121
  let e := s.localA exceptional71
  let d := algebraMap ℚ K s.twist
  have he : e^2 = (85121 : K) := by
    simpa [e,s,PairSeed.a] using exceptional_localA_sq s exceptional71
  have hd : d = -19*e^2 := by rw [he]; norm_num [d,s,PairSeed.twist]
  have hc : -(e^2*(1:K)) ≠ 0 := by rw [he]; norm_num
  refine {
    W := place71Abscissa (place71RootMap z)
    Wbar := place71Abscissa (-place71RootMap z)
    h := h71
    scale := Units.mk0 _ hc
    Wmonic := quadratic_monic _ _
    WbarMonic := quadratic_monic _ _
    Wdegree := quadratic_natDegree _ _
    WbarDegree := quadratic_natDegree _ _
    equation := ?_
    graph_left := ?_
    support := ?_
    zero := ?_
    action := place71_abscissa_action z hz }
  · change neighborPolynomial d-(C e*qpol h71)^2 = C (-(e^2*1))*qpol P1.U*_
    rw [hG]
    apply chart_equation hd
    have h : QPoly.trim (QPoly.add (QPoly.pow h71 2) (QPoly.scale 19 f)) =
        QPoly.trim (QPoly.mul P1.U g71) := by decide +kernel
    simpa [qpol,Polynomial.algebraMap_eq] using QPoly.eval_eq_of_trim_eq (X : K[X]) h
  · change curveGraph d (qpol P1.U) (C e*qpol h71) = curveGraph d (qpol P1.U) (C (e*algebraMap ℚ K 1)*qpol P1.V)
    apply replace_graph_ordinate (D := C e*qpol [2,1])
    have h : QPoly.trim h71 = QPoly.trim (QPoly.add P1.V (QPoly.mul P1.U [2,1])) := by decide +kernel
    have hp : qpol (K:=K) h71 = qpol P1.V + qpol P1.U*qpol [2,1] := by
      simpa only [qpol,QPoly.eval_add,QPoly.eval_mul] using QPoly.eval_eq_of_trim_eq (X : K[X]) h
    rw [hp,map_one,mul_one]
    ring
  · intro E _ _ _ _ x hx
    rw [hG,aeval_qpol] at hx
    rw [hG,place71_derivative_polynomial,aeval_qpol]
    have h := place71_support x hx
    exact h.2
  · rw [hG]
    norm_num [qpol,g71,h71,QPoly.eval,Polynomial.algebraMap_eq]

#print axioms dyadicExceptionalChart
#print axioms place71ExceptionalChart
end
end Seven.Tower.Pairing
