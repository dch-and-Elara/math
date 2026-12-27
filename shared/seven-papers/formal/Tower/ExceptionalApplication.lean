import Tower.ExceptionalGlobal
import Tower.ExceptionalCochain

namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford RationalSites NeighborPicard Ambient Signed
noncomputable section

namespace ExceptionalChart
variable {s : PairSeed} {v : Place} (T : ExceptionalChart s v)

private theorem right_ordinate_support (b : Bool) :
    IsCoprime (qpol s.right.U : (LocalClosure v)[X])
      ((if b then -s.ordinate true (s.localB v) else s.ordinate true (s.localB v))-T.ordinate) := by
  let K := LocalClosure v
  let J := s.ordinate true (s.localB v)
  let d := algebraMap ℚ K s.twist
  let J' := if b then -J else J
  apply coprime_over_closure
  intro x hx hn
  change aeval x (J'-T.ordinate) = 0 at hn
  rw [map_sub,sub_eq_zero] at hn
  have hQ : qpol s.right.U ∣ neighborPolynomial d-J^2 :=
    ap_source_on_curve s true _ (exceptional_localB_sq s v)
  have hY := aeval_eq_zero_of_dvd_aeval_eq_zero hQ hx
  rw [map_sub,sub_eq_zero,map_pow] at hY
  have hsq : J'^2 = J^2 := by cases b <;> simp [J']
  have hh : aeval x (neighborPolynomial d-T.ordinate^2) = 0 := by
    rw [map_sub,map_pow,← hn,← map_pow,hsq,map_pow,hY,sub_self]
  change aeval x (neighborPolynomial d-(C (s.localA v)*qpol T.h)^2) = 0 at hh
  rw [T.equation,map_mul,map_mul,aeval_C] at hh
  have hscalar : algebraMap K (AlgebraicClosure K) (T.scale : K) ≠ 0 :=
    (_root_.map_ne_zero _).mpr T.scale.ne_zero
  have hP : aeval x (qpol (K:=K) s.left.U) ≠ 0 := by
    rw [aeval_qpol] at hx ⊢
    exact fun he => s.source_disjoint x he hx
  exact (T.support x ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hscalar hP))).2.1 (by
    rw [← aeval_qpol (K:=K)]; exact hx)

private theorem abscissa_off_branch {G : QPoly} (hG : T.W*T.Wbar = qpol G)
    (h : ∀ x : AlgebraicClosure (LocalClosure v), QPoly.eval x G = 0 → QPoly.eval x f ≠ 0) :
    IsCoprime T.W ((neighborAPCurve s.twist).f (LocalClosure v)) := by
  apply coprime_over_closure
  intro x hx
  have hprod : aeval x (T.W*T.Wbar) = 0 := by rw [map_mul,hx,zero_mul]
  rw [hG,aeval_qpol] at hprod
  change aeval x (neighborPolynomial (algebraMap ℚ (LocalClosure v) s.twist)) ≠ 0
  rw [neighbor_eq,map_mul,aeval_C,aeval_qpol]
  exact mul_ne_zero ((_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr s.twist_ne)) (h x hprod)

set_option backward.isDefEq.respectTransparency false in
/-- The checked ideal identities give the two principal divisors in the
    local application of the general AP formula. -/
def apLocal (hF : IsCoprime T.W ((neighborAPCurve s.twist).f (LocalClosure v))) :
    APLocalGraph (neighborAPCurve s.twist) (signedAPGraphs s) v := by
  let K := LocalClosure v
  let d := algebraMap ℚ K s.twist
  refine {
    W := T.W
    H := T.ordinate
    denom := T.Wbar
    monic := ⟨T.Wmonic,T.WbarMonic⟩
    degree := ⟨T.Wdegree,T.WbarDegree⟩
    points := ?_
    affine_support := hF
    first_domain := ?_
    second_domain := ?_
    first_principal := ?_
    second_principal := ?_
    trivializes := ?_ }
  · change T.W ∣ neighborPolynomial d-(C (s.localA v)*qpol T.h)^2
    rw [T.equation]
    exact (dvd_mul_right T.W T.Wbar).trans (dvd_mul_left _ _)
  · rw [signed_ap_Q,signed_ap_right_at]
    exact ⟨(T.right_disjoint_W true).symm,T.Wbar_zero,T.ordinate_zero,T.right_ordinate_support⟩
  · rw [signed_ap_Q]
    exact ⟨T.right_disjoint_W false,T.W_zero⟩
  · intro g
    dsimp only
    rw [signed_ap_U,signed_ap_left_at]
    change (if (s.localBits v g).1 then
      s.sourceIdeal false (s.localA v) * T.localIdeal * Ideal.span {coordC d T.Wbar} =
        Ideal.span {coordY d-coordC d T.ordinate} *
          curveGraph d (T.W.map (Jacobian.gal v g).toRingEquiv.toRingHom)
            (T.ordinate.map (Jacobian.gal v g).toRingEquiv.toRingHom)
      else T.localIdeal = curveGraph d (T.W.map (Jacobian.gal v g).toRingEquiv.toRingHom)
            (T.ordinate.map (Jacobian.gal v g).toRingEquiv.toRingHom))
    rw [T.action,T.ordinate_action]
    split
    · exact T.principal
    · rfl
  · dsimp only
    rw [signed_ap_Q,signed_ap_right_at]
    have h : s.ordinate true (-s.localB v) = -s.ordinate true (s.localB v) := by
      simp [PairSeed.ordinate,neg_mul,map_neg]
    rw [← h]
    exact s.right_principal_quotient _ (exceptional_localB_sq s v)
  · have u : IsUnit ((signedAPGraphs s).leftIdeal (neighborAPCurve s.twist) : FracIdeal ((neighborAPCurve s.twist).Affine Primes.Data.L)) := by
      rw [signed_ap_left_ideal]
      exact s.source_unit false _ (sq _)
    refine ⟨T.localUnit,u,fun g => ?_⟩
    change (geometric s.twist).embed v
      (if (s.localBits v g).1 then idealClass ((signedAPGraphs s).leftIdeal (neighborAPCurve s.twist)) u else 0) =
      @Sub.sub (Pic s.twist K) _ ((geometric s.twist).localAct v g T.localDivisorClass) T.localDivisorClass
    rw [signed_ap_left_class]
    exact T.trivializes g

theorem apLocal_raw (hF : IsCoprime T.W ((neighborAPCurve s.twist).f (LocalClosure v))) :
    (T.apLocal hF).raw = T.rawCochain := by
  funext g h
  unfold APLocalGraph.raw ExceptionalChart.rawCochain ExceptionalChart.firstValue ExceptionalChart.secondValue
  rw [signed_ap_Q,signed_ap_right_at]
  rfl

end ExceptionalChart

namespace AlgebraicCurveAP
variable {B : RelativeBrauer} {F : LocalBrauerComparison B} (P : AlgebraicCurveAP F)

theorem dyadic {hx : (Signed.eigen PairSeed.minus79 false).Soluble}
    {hy : (Signed.eigen PairSeed.minus79 true).Soluble}
    (A : PairSeed.ChartArithmetic) (t z : QuadTwo) (ht : star t = t) (hz : star z = -z)
    (hG : dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z) *
        dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z) = qpol (K:=LocalClosure dyadicPlace) g2) :
    F.represents dyadicPlace (dyadicGraphCochain t z)
      (P.classAt (neighborAPCurve PairSeed.minus79.twist) (signedAPGraphs .minus79) dyadicPlace) := by
  let s := PairSeed.minus79
  let T := dyadicExceptionalChart t z ht hz hG
  have hf := T.abscissa_off_branch hG (fun x hx => (dyadic_support x hx).1)
  have h := P.formula (neighborAPCurve s.twist) (signedAPGraphs s) (signed_ap_global s) (signed_ap_sha s hx hy)
    dyadicPlace (T.apLocal hf)
  rwa [T.apLocal_raw hf,dyadic_raw_cochain A t z ht hz hG] at h

theorem at71 {hx : (Signed.eigen PairSeed.common85121 false).Soluble}
    {hy : (Signed.eigen PairSeed.common85121 true).Soluble}
    (z : Quad71) (hz : star z = -z)
    (hG : place71Abscissa (place71RootMap z) * place71Abscissa (-place71RootMap z) =
        qpol (K:=LocalClosure exceptional71) g71) :
    F.represents exceptional71 (place71GraphCochain z)
      (P.classAt (neighborAPCurve PairSeed.common85121.twist) (signedAPGraphs .common85121) exceptional71) := by
  let s := PairSeed.common85121
  let T := place71ExceptionalChart z hz hG
  have hf := T.abscissa_off_branch hG (fun x hx => (place71_support x hx).1)
  have h := P.formula (neighborAPCurve s.twist) (signedAPGraphs s) (signed_ap_global s) (signed_ap_sha s hx hy)
    exceptional71 (T.apLocal hf)
  rwa [T.apLocal_raw hf,place71_raw_cochain z hz hG] at h

end AlgebraicCurveAP

namespace SignedAPFormula
variable {s : PairSeed} {I : Involutions} {hx : (Signed.eigen s false).Soluble} {hy : (Signed.eigen s true).Soluble}
  {p : (right s.twist).Classes →+ (right s.twist).Classes →+ QmodZ}
  (G : SignedAPFormula s I hx hy p) (P : AlgebraicCurveAP G.brauer)

/-- A family constructed by `P.classAt` satisfies this equality by
    reflexivity. A sum of invariants alone does not identify its local classes. -/
def usesCurveAP : Prop :=
  ∀ v, G.localClass v = P.classAt (neighborAPCurve s.twist) (signedAPGraphs s) v

theorem dyadic_from_curveAP (hAP : G.usesCurveAP P) (A : PairSeed.ChartArithmetic) :
    s = .minus79 → ∀ t z : QuadTwo, star t = t → star z = -z → z ≠ 0 →
      dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z) *
        dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z) = qpol (K:=LocalClosure dyadicPlace) g2 →
      G.brauer.represents dyadicPlace (dyadicGraphCochain t z) (G.localClass dyadicPlace) := by
  rintro rfl t z ht hz _ hG
  rw [hAP dyadicPlace]
  exact P.dyadic (hx := hx) (hy := hy) A t z ht hz hG

theorem at71_from_curveAP (hAP : G.usesCurveAP P) :
    s = .common85121 → ∀ z : Quad71, star z = -z → z ≠ 0 →
      place71Abscissa (place71RootMap z) * place71Abscissa (-place71RootMap z) =
        qpol (K:=LocalClosure exceptional71) g71 →
      G.brauer.represents exceptional71 (place71GraphCochain z) (G.localClass exceptional71) := by
  rintro rfl z hz _ hG
  rw [hAP exceptional71]
  exact P.at71 (hx := hx) (hy := hy) z hz hG

end SignedAPFormula

#print axioms ExceptionalChart.apLocal
#print axioms SignedAPFormula.dyadic_from_curveAP
#print axioms SignedAPFormula.at71_from_curveAP
end
end Seven.Tower.Pairing
