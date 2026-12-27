import Tower.SignedHalfChart

namespace Seven.Tower.Pairing
open Polynomial RationalSites Seven.Mumford NeighborPicard
noncomputable section
namespace PairSeed

variable (s : PairSeed) {K : Type} [Field K] [Algebra ℚ K] (m e : K)

theorem residual (hm : QPoly.eval m s.halfInput.D = 0)
    (he : e^2 = algebraMap ℚ K s.a) :
    neighborPolynomial (algebraMap ℚ K s.twist) - (halfOrdinate s.halfInput m e)^2 =
      C (-(e*m)^2) * qpol s.left.U * halfAbscissa s.halfInput m ^ 2 := by
  have htw : algebraMap ℚ K s.twist = -(algebraMap ℚ K s.left.A)*e^2 := by
    rw [he,← map_neg,← map_mul,s.transport.1]
  have hh : (BPoly.specialize m s.halfInput.h)^2 + C (algebraMap ℚ K s.left.A)*qpol f =
      C (m^2) * qpol s.left.U * halfAbscissa s.halfInput m ^ 2 := by
    cases s with
    | minus79 =>
      change QPoly.eval m octic1027 = 0 at hm
      simpa only [BPoly.specialize,halfAbscissa,qpol,input1027,ScalarInput.h,P2,map_pow,
        Polynomial.algebraMap_eq,IsScalarTower.algebraMap_apply ℚ K K[X],halfInput,left] using
        half1027_at_root (C m) X (by rw [Mumford.eval_C,hm,map_zero])
    | common85121 | positive85121 | positive3617 =>
      change QPoly.eval m octic19 = 0 at hm
      simpa only [BPoly.specialize,halfAbscissa,qpol,input19,ScalarInput.h,P1,map_pow,
        Polynomial.algebraMap_eq,IsScalarTower.algebraMap_apply ℚ K K[X],halfInput,left] using
        half19_at_root (C m) X (by rw [Mumford.eval_C,hm,map_zero])
  rw [neighbor_eq,htw,halfOrdinate]
  simp only [map_mul,map_pow,map_neg] at hh ⊢
  linear_combination -(C e)^2*hh

theorem half_avoids (hm : QPoly.eval m s.halfInput.D = 0) :
    IsCoprime (halfAbscissa s.halfInput m) (qpol s.right.U) ∧
    IsCoprime (halfAbscissa s.halfInput m) (qpol f) := by
  obtain ⟨_,_,_,_,_,a,b⟩ := s.separated m hm
  have hW : halfAbscissa s.halfInput m = quadratic (QPoly.eval m s.halfInput.wLinear) (QPoly.eval m s.halfInput.wConstant) := by
    unfold halfAbscissa BPoly.specialize
    rw [eval_wExpression,Mumford.eval_C,Mumford.eval_C]
    unfold quadratic
    ring
  rw [hW]
  exact ⟨(isUnit_resultant_iff_isCoprime (quadratic_monic _ _)).mp (isUnit_iff_ne_zero.mpr b),
    (isUnit_resultant_iff_isCoprime (quadratic_monic _ _)).mp (isUnit_iff_ne_zero.mpr a)⟩

theorem half_divides (hm : QPoly.eval m s.halfInput.D = 0) (he : e^2 = algebraMap ℚ K s.a) :
    halfAbscissa s.halfInput m ∣
      neighborPolynomial (algebraMap ℚ K s.twist) - (halfOrdinate s.halfInput m e)^2 := by
  rw [s.residual m e hm he]
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _

theorem denom_ne (w : K) (hm : QPoly.eval m s.halfInput.D = 0)
    (he : e^2 = algebraMap ℚ K s.a) (hw : w^2 = algebraMap ℚ K s.b) (b : Bool) :
    IsCoprime (qpol s.right.U)
      ((if b then -s.ordinate true w else s.ordinate true w) - halfOrdinate s.halfInput m e) := by
  apply coprime_over_closure
  intro x hx hzero
  have hW : aeval x (halfAbscissa s.halfInput m) ≠ 0 := by
    intro hz
    obtain ⟨a,c,eq⟩ := (s.half_avoids m hm).1
    have := congrArg (aeval x) eq
    simp [hx,hz] at this
  rw [aeval_qpol] at hx
  have hU : aeval x (qpol (K:=K) s.left.U) ≠ 0 := by
    rw [aeval_qpol]
    exact fun h => s.source_disjoint x h hx
  let i := algebraMap K (AlgebraicClosure K)
  have eq := (s.points (i e) (i w) x
    (by rw [← map_pow,he]; exact (IsScalarTower.algebraMap_apply ℚ K _ _).symm)
    (by rw [← map_pow,hw]; exact (IsScalarTower.algebraMap_apply ℚ K _ _).symm)).2 hx
  have h : aeval x (neighborPolynomial (algebraMap ℚ K s.twist)) =
      aeval x (s.ordinate true w)^2 := by
    rw [neighbor_eq,map_mul,aeval_C,aeval_qpol,ordinate,map_mul,aeval_C,aeval_qpol,
      map_mul,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    exact eq.symm
  have hn : e*m ≠ 0 := mul_ne_zero (fun h => by
    rw [h,zero_pow (by decide)] at he
    exact s.radicand_ne false ((algebraMap ℚ K).injective (he.symm.trans (map_zero _).symm)))
    (s.separated m hm).1
  have nz := congrArg (aeval x) (s.residual m e hm he)
  rw [map_sub,map_pow,h,map_mul,map_mul,map_pow,aeval_C] at nz
  have z : aeval x (s.ordinate true w)^2 = aeval x (halfOrdinate s.halfInput m e)^2 := by
    rw [map_sub,sub_eq_zero] at hzero
    rw [← hzero]
    cases b <;> simp
  rw [z,sub_self] at nz
  exact (mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr (neg_ne_zero.mpr
    (pow_ne_zero 2 hn))) hU) (pow_ne_zero 2 hW)) nz.symm

end PairSeed
end
#print axioms PairSeed.denom_ne
end Seven.Tower.Pairing
