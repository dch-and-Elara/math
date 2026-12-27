import Tower.ExceptionalAP

namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford RationalSites Primes.Data NeighborPicard Ambient Signed
noncomputable section

def neighborAPCurve (d : ℚ) [NeZero d] : OddAPCurve where
  f K _ _ := neighborPolynomial (algebraMap ℚ K d)
  map_f i := by simp [neighborPolynomial]
  degree _ := neighbor_degree _ ((_root_.map_ne_zero _).mpr (NeZero.ne d))
  separable _ := neighbor_separable _ ((_root_.map_ne_zero _).mpr (NeZero.ne d))
  branch _ := by simp [neighborPolynomial]
  domain _ := NeighborPicard.coordinateDomain d _

theorem neighbor_ap_coeff (d : ℚ) [NeZero d] : (neighborAPCurve d).coeff = geometric d := rfl

def signedAPGraphs (s : PairSeed) : APGraphPair where
  u := (s.left.U[1]!,s.left.U[0]!)
  q := (s.right.U[1]!,s.right.U[0]!)
  jLeft := s.ordinate false (root s.a)
  jRight := s.ordinate true (root s.b)
  χ := s.bits
  ε := s.globalCorrection

theorem signed_ap_U (s : PairSeed) (K : Type) [Field K] [Algebra ℚ K] :
    (signedAPGraphs s).U K = qpol s.left.U := by
  cases s <;> simp [signedAPGraphs,APGraphPair.U,PairSeed.left,P1,P2,qpol,quadratic,QPoly.eval] <;> ring

theorem signed_ap_Q (s : PairSeed) (K : Type) [Field K] [Algebra ℚ K] :
    (signedAPGraphs s).Q K = qpol s.right.U := by
  cases s <;> simp [signedAPGraphs,APGraphPair.Q,PairSeed.right,P2,P3,P4,qpol,quadratic,QPoly.eval] <;> ring

theorem signed_ap_left_at (s : PairSeed) (v : Place) :
    (signedAPGraphs s).leftAt v = s.ordinate false (s.localA v) := by
  unfold APGraphPair.leftAt signedAPGraphs PairSeed.ordinate PairSeed.localA
  rw [Polynomial.map_mul,Polynomial.map_C,PairSeed.map_qpol]
  change C ((Jacobian.incl v) (root s.a * algebraMap ℚ L (s.sourceScale false)))*_ = _
  rw [map_mul,(Jacobian.incl v).commutes]

theorem signed_ap_right_at (s : PairSeed) (v : Place) :
    (signedAPGraphs s).rightAt v = s.ordinate true (s.localB v) := by
  unfold APGraphPair.rightAt signedAPGraphs PairSeed.ordinate PairSeed.localB
  rw [Polynomial.map_mul,Polynomial.map_C,PairSeed.map_qpol]
  change C ((Jacobian.incl v) (root s.b * algebraMap ℚ L (s.sourceScale true)))*_ = _
  rw [map_mul,(Jacobian.incl v).commutes]

theorem signed_ap_left_ideal (s : PairSeed) :
    (signedAPGraphs s).leftIdeal (neighborAPCurve s.twist) = s.sourceIdeal false (root s.a) := by
  unfold APGraphPair.leftIdeal
  rw [signed_ap_U]
  rfl

theorem signed_ap_right_ideal (s : PairSeed) :
    (signedAPGraphs s).rightIdeal (neighborAPCurve s.twist) = s.sourceIdeal true (root s.b) := by
  unfold APGraphPair.rightIdeal
  rw [signed_ap_Q]
  rfl

theorem signed_ap_left_class (s : PairSeed)
    (h : IsUnit ((signedAPGraphs s).leftIdeal (neighborAPCurve s.twist) : FracIdeal ((neighborAPCurve s.twist).Affine L))) :
    idealClass ((signedAPGraphs s).leftIdeal (neighborAPCurve s.twist)) h =
      (s.sourcePoint false : Pic s.twist L) := by
  unfold PairSeed.sourcePoint PairSeed.sourceClass
  congr 1
  exact signed_ap_left_ideal s

theorem signed_ap_right_class (s : PairSeed)
    (h : IsUnit ((signedAPGraphs s).rightIdeal (neighborAPCurve s.twist) : FracIdeal ((neighborAPCurve s.twist).Affine L))) :
    idealClass ((signedAPGraphs s).rightIdeal (neighborAPCurve s.twist)) h =
      (s.sourcePoint true : Pic s.twist L) := by
  unfold PairSeed.sourcePoint PairSeed.sourceClass
  congr 1
  exact signed_ap_right_ideal s

theorem ap_source_on_curve (s : PairSeed) (r : Bool) {K : Type} [Field K] [Algebra ℚ K]
    (e : K) (he : e^2 = algebraMap ℚ K (s.radicand r)) :
    qpol (s.source r).U ∣ neighborPolynomial (algebraMap ℚ K s.twist) - (s.ordinate r e)^2 := by
  let u := e * algebraMap ℚ K (s.sourceScale r)
  have ht : -(algebraMap ℚ K (s.source r).A) * u^2 = algebraMap ℚ K s.twist := by
    rw [show u^2 = e^2 * (algebraMap ℚ K (s.sourceScale r))^2 by rw [mul_pow],
      he,← map_pow,← map_neg,← mul_assoc,← map_mul,← map_mul,s.source_transport]
  have h := congrArg (aeval (R:=ℚ) (X : K[X])) (s.source_identity r)
  change aeval (R:=ℚ) (X : K[X]) (_ ^ 2 + _ * _) = aeval (R:=ℚ) (X : K[X]) (_ * _) at h
  simp only [map_add,map_mul,map_pow,aeval_C,aeval_polynomial] at h
  change qpol (s.source r).V ^ 2 + (algebraMap ℚ K[X]) (s.source r).A * qpol f =
    qpol (s.source r).U * qpol (s.sourceK r) at h
  rw [IsScalarTower.algebraMap_apply ℚ K K[X],Polynomial.algebraMap_eq] at h
  refine ⟨-(C u^2*qpol (s.sourceK r)),?_⟩
  rw [neighbor_eq,← ht,PairSeed.ordinate]
  change C (-(algebraMap ℚ K (s.source r).A)*u^2)*qpol f-(C u*qpol (s.source r).V)^2 = _
  simp only [map_neg,map_mul,map_pow]
  linear_combination -(C u)^2*h

private theorem ap_ordinate_sign (s : PairSeed) (r : Bool) (g : Absolute) :
    (s.ordinate r (root (s.radicand r))).map g.toAlgHom.toRingHom =
      if character (s.radicand r) g then -s.ordinate r (root (s.radicand r))
      else s.ordinate r (root (s.radicand r)) := by
  unfold PairSeed.ordinate
  rw [Polynomial.map_mul,Polynomial.map_C,PairSeed.map_qpol]
  change C (g (root (s.radicand r)*algebraMap ℚ L (s.sourceScale r)))*qpol (s.source r).V = _
  rw [map_mul,g.commutes,quadratic_root_sign]
  split <;> simp [map_neg,neg_mul]

private theorem source_abscissa_at_zero (s : PairSeed) (r : Bool) {K : Type}
    [Field K] [Algebra ℚ K] : (qpol (K:=K) (s.source r).U).eval 0 = algebraMap ℚ K (s.source r).U[0]! := by
  cases s <;> cases r <;>
    simp [PairSeed.source,PairSeed.left,PairSeed.right,P1,P2,P3,P4,qpol,QPoly.eval]

theorem signed_ap_kappa (s : PairSeed) : (signedAPGraphs s).κ = algebraMap ℚ L (crossEval s.left s.right) := by
  unfold APGraphPair.κ graphEvalInfinity crossEval
  have h := BPoly.eval_quadNorm_resultant (0:L) [s.left.U[1]!] [s.left.U[0]!] (BPoly.lift s.right.U)
  rw [specialize_lift, QPoly.eval_singleton,QPoly.eval_singleton] at h
  rw [show quadratic (algebraMap ℚ L s.left.U[1]!) (algebraMap ℚ L s.left.U[0]!) = (signedAPGraphs s).U L from rfl,
    ← signed_ap_Q s L] at h
  rw [← h,signed_ap_U,show s.left = s.source false from rfl,source_abscissa_at_zero,map_div₀,map_pow]
  have eval0 (p : QPoly) : QPoly.eval (0:L) p = algebraMap ℚ L (QPoly.eval (0:ℚ) p) := by
    cases p <;> simp [QPoly.eval]
  rw [eval0]

set_option maxHeartbeats 1300000 in
theorem signed_ap_global (s : PairSeed) : (signedAPGraphs s).Global (neighborAPCurve s.twist) := by
  constructor
  · rw [signed_ap_U,signed_ap_Q]
    have hz (r : Bool) : (qpol (s.source r).U : L[X]).eval 0 ≠ 0 := by
      rw [← show aeval (R:=L) (0:L) (qpol (s.source r).U) = (qpol (s.source r).U : L[X]).eval 0 by simp,
        aeval_qpol]
      exact source_support_away_from_zero _ (s.source_mem r)
    exact ⟨hz false,hz true⟩
  · rw [signed_ap_U,signed_ap_Q]
    exact coprime_over_closure (fun x hx => by rw [aeval_qpol] at hx ⊢; exact s.source_disjoint x hx)
  · rw [signed_ap_U,signed_ap_Q]
    let d := algebraMap ℚ L s.twist
    change IsCoprime (qpol s.left.U) (neighborPolynomial d) ∧ IsCoprime (qpol s.right.U) (neighborPolynomial d)
    rw [neighbor_eq]
    have hc {r : Bool} : IsCoprime (qpol (K:=L) (s.source r).U) (qpol f) := by
      apply coprime_over_closure
      intro x hx
      rw [aeval_qpol] at hx ⊢
      exact (branch_support x _ (s.source_mem r) hx).1
    have hu : IsUnit (C (algebraMap ℚ L s.twist)) :=
      ((isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero _).mpr s.twist_ne)).map C)
    exact ⟨(isCoprime_mul_unit_left_right hu _ _).mpr (hc (r:=false)),
      (isCoprime_mul_unit_left_right hu _ _).mpr (hc (r:=true))⟩
  · rw [signed_ap_U,signed_ap_Q]
    exact ⟨ap_source_on_curve s false _ (sq _),ap_source_on_curve s true _ (sq _)⟩
  · exact s.bits_lc
  · exact s.bits_mul
  · intro g
    exact ⟨ap_ordinate_sign s false g,ap_ordinate_sign s true g⟩
  · rw [signed_ap_left_ideal,signed_ap_U]
    let d := algebraMap ℚ L s.twist
    change s.sourceIdeal false (root s.a) * curveGraph d (qpol s.left.U) (-s.ordinate false (root s.a)) =
      Ideal.span {coordC d (qpol s.left.U)}
    have h : s.ordinate false (-root s.a) = -s.ordinate false (root s.a) := by
      simp [PairSeed.ordinate,neg_mul,map_neg]
    rw [← h]
    exact s.source_graph_opposite false _ (sq _)
  · rw [signed_ap_right_ideal,signed_ap_Q]
    have h : s.ordinate true (-root s.b) = -s.ordinate true (root s.b) := by
      simp [PairSeed.ordinate,neg_mul,map_neg]
    have hgraph : (neighborAPCurve s.twist).graph (qpol s.right.U) (-(signedAPGraphs s).jRight) =
        s.sourceIdeal true (-root s.b) := by
      change curveGraph (algebraMap ℚ L s.twist) (qpol s.right.U) (-(s.ordinate true (root s.b))) = _
      rw [← h]
      rfl
    rw [hgraph]
    exact s.right_principal_quotient _ (sq _)
  · exact branch_at_zero ((_root_.map_ne_zero _).mpr s.twist_ne)
  · unfold APGraphPair.κ graphEvalInfinity APGraphPair.U APGraphPair.Q
    rw [quadratic_resultant_swap]
  · exact s.globalCorrection_lc
  · exact s.global_use.nonzero
  · intro g h k
    rw [signed_ap_kappa]
    exact s.cups_boundary g h k

theorem signed_ap_sha (s : PairSeed) (hx : (Signed.eigen s false).Soluble) (hy : (Signed.eigen s true).Soluble) :
    (signedAPGraphs s).Sha (neighborAPCurve s.twist) := by
  let u : IsUnit ((signedAPGraphs s).leftIdeal (neighborAPCurve s.twist) : FracIdeal ((neighborAPCurve s.twist).Affine L)) := by
    rw [signed_ap_left_ideal]
    exact s.source_unit false _ (sq _)
  let q : IsUnit ((signedAPGraphs s).rightIdeal (neighborAPCurve s.twist) : FracIdeal ((neighborAPCurve s.twist).Affine L)) := by
    rw [signed_ap_right_ideal]
    exact s.source_unit true _ (sq _)
  refine ⟨u,q,?_,?_⟩
  · change _ ∈ (geometric s.twist).cycles
    rw [signed_ap_left_class]
    exact (s.representative false hx).2
  · change _ ∈ (geometric s.twist).cycles
    rw [signed_ap_right_class]
    exact (s.representative true hy).2

/-- Build the existing signed formula record from the canonical AP local
    family and the global sum formula for the chosen pairing. -/
def AlgebraicCurveAP.signedFormula {B : RelativeBrauer} {F : LocalBrauerComparison B}
    (P : AlgebraicCurveAP F) (s : PairSeed) (I : Involutions)
    (hx : (Signed.eigen s false).Soluble) (hy : (Signed.eigen s true).Soluble)
    (p : (right s.twist).Classes →+ (right s.twist).Classes →+ QmodZ)
    (sum : p (Signed.ofSign s false I hx) (Signed.ofSign s true I hy) =
      ∑ᶠ v, B.invariant v (P.classAt (neighborAPCurve s.twist) (signedAPGraphs s) v)) :
    SignedAPFormula s I hx hy p :=
  ⟨B,F,P.classAt (neighborAPCurve s.twist) (signedAPGraphs s),sum⟩

#print axioms signed_ap_left_at
#print axioms signed_ap_right_at
#print axioms signed_ap_global
#print axioms signed_ap_sha
end
end Seven.Tower.Pairing
