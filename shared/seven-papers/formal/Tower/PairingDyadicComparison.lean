import Tower.PairingExceptionalEmbedding
import Tower.PairingDyadicSign
import Tower.PairingNormTransport
import Tower.PairingGoodAP

namespace Seven.Tower.Pairing
open Polynomial RationalSites Seven.Mumford LocalBrauerComparison
noncomputable section

local instance dyadicComparisonPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance dyadicComparisonField : Fact (∀ r : ℚ_[2], r^2 ≠ 13 + 0*r) := quadraticTwo
local instance dyadicComparisonCharZero : CharZero QuadTwo := Algebra.charZero_of_charZero ℚ_[2] QuadTwo
local instance dyadicComparisonAlgebra : Algebra (completion dyadicPlace) QuadTwo := by
  change Algebra ℚ_[2] QuadTwo
  infer_instance

def dyadicGraphCochain (t z : QuadTwo) : LocalTwoCochain dyadicPlace :=
  let s := PairSeed.minus79
  let Q := quadratic (-30 : LocalClosure dyadicPlace) (-3)
  let W := dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z)
  let W' := dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z)
  commonQuadraticCochain dyadicPlace (s.localB dyadicPlace)
    (graphEvalZero Q (-(C (s.localB dyadicPlace)*qpol P4.V)) (C (s.localA dyadicPlace)*qpol h2) W' /
      (graphEvalInfinity Q W * (32/3)))

private theorem dyadic_R_ne (t z : QuadTwo)
    (hG : dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z) *
        dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z) = qpol (K:=LocalClosure dyadicPlace) g2) :
    graphEvalInfinity (quadratic (-30 : QuadTwo) (-3)) (dyadicAbscissa t z) ≠ 0 := by
  intro h
  have hmap := (graphEvalInfinity_map dyadicRootMap.toRingHom (quadratic (-30 : QuadTwo) (-3))
    (dyadicAbscissa t z)).trans (by rw [h,map_zero])
  rw [dyadic_abscissa_map] at hmap
  simp [quadratic,map_ofNat] at hmap
  have hQ : qpol (K:=LocalClosure dyadicPlace) P4.U = quadratic (-30) (-3) := by
    simp [P4,qpol,quadratic,QPoly.eval]
    ring
  have hW : (dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z)).Monic := quadratic_monic _ _
  have h₀ : (qpol (K:=LocalClosure dyadicPlace) g2).eval 0 ≠ 0 := by
    rw [← show aeval (R:=LocalClosure dyadicPlace) (0:LocalClosure dyadicPlace)
      (qpol g2) = (qpol g2).eval 0 by simp,aeval_qpol]
    norm_num [g2,QPoly.eval]
  have hn := graph_eval_ne_of_factor hW hG h₀ (Q:=qpol P4.U)
    (fun x hx => by rw [aeval_qpol]; exact (dyadic_support x hx).2.2.1)
  rw [hQ] at hn
  exact hn (by simpa [quadratic,neg_mul,Polynomial.C_neg,Polynomial.C_ofNat,map_ofNat] using hmap)

set_option backward.isDefEq.respectTransparency false in
/-- Neither orientation of the fixed dyadic ordinate changes the cyclic
class. The first comparison uses the explicit local graph evaluation,
the second uses the norm of its conjugate factor and the sign norm. -/
theorem LocalBrauerComparison.dyadic_from_graph {B : RelativeBrauer} (F : LocalBrauerComparison B)
    (A : PairSeed.ChartArithmetic) (u : B.Br dyadicPlace)
    (raw : ∀ t z : QuadTwo, star t = t → star z = -z → z ≠ 0 →
      dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z) *
          dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z) = qpol (K:=LocalClosure dyadicPlace) g2 →
      F.represents dyadicPlace (dyadicGraphCochain t z) u) :
    u = B.symbol ((A.charts .minus79).row 0)
      (A.radicand_ne .minus79 0) (A.parameter_ne .minus79 0) := by
  obtain ⟨t,z,ht,hz,hzn,hG⟩ := dyadic_local_factors
  let L := (A.charts .minus79).row 0
  let s := PairSeed.minus79
  let e := s.localA dyadicPlace
  let w := s.localB dyadicPlace
  let i : ℚ_[2] →+* LocalClosure dyadicPlace := algebraMap (completion dyadicPlace) (LocalClosure dyadicPlace)
  let R := graphEvalInfinity (quadratic (-30 : QuadTwo) (-3)) (dyadicAbscissa t z)
  let H : ℚ_[2]ˣ := Units.mk0 171 (by norm_num)
  let Z : ℚ_[2]ˣ := Units.mk0 (32/3) (by norm_num)
  let R' : QuadTwoˣ := Units.mk0 R (dyadic_R_ne t z hG)
  let D : ℚ_[2]ˣ := Units.map QuadraticAlgebra.norm R'
  have hd : QNorm L.radicand (D : ℚ_[2]) := by
    obtain ⟨q,hq⟩ := minus_dyadic_squareclass
    have hqn : q ≠ 0 := by rintro rfl; norm_num at hq
    change QNorm (79/19 : ℚ_[2]) (QuadraticAlgebra.norm R)
    rw [hq]
    exact norm_square_multiplier hqn (quadratic_norm_has_witness R)
  let r₀ : ℚ_[2] := (A.ratio2 : ℚ_[2])
  have h₀' : (19 : ℚ_[2])*(A.ratio2 : ℚ_[2])^2 = 1027 := by
    simpa only [map_mul,map_pow,map_ofNat,PadicInt.Coe.ringHom_apply] using
      congrArg (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2]) A.dyadicRoot
  have h₀ : 19*r₀^2 = 1027 := h₀'
  let N₀ : ℚ_[2]ˣ := Units.mk0 (dyadicNumerator r₀) (dyadic_numerator_ne r₀ h₀).1
  have hparam : L.parameter = (↑(N₀/Z) : ℚ_[2]) := by
    change (↑(-262656*A.ratio2-10621440 : ℤ_[2]) : ℚ_[2])/(32/3) =
      dyadicNumerator r₀/(32/3)
    simp [dyadicNumerator,r₀,PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_neg]
    rfl
  have hR := dyadic_eval_denominator_norm t z ht hz
  have hH : (qpol (K:=LocalClosure dyadicPlace) h2).eval 0 = i (H : ℚ_[2]) := by
    simp [i,qpol,h2,QPoly.eval,Polynomial.algebraMap_eq,H,map_ofNat]
  have hclass (r : ℚ_[2]) (hr : 19*r^2 = 1027) (hw : w = i r * e)
      (hsign : normClass L.radicand (Units.mk0 (dyadicNumerator r) (dyadic_numerator_ne r hr).1) =
        normClass L.radicand N₀) :
      u = B.symbol L (A.radicand_ne .minus79 0) (A.parameter_ne .minus79 0) := by
    let N : ℚ_[2]ˣ := Units.mk0 (dyadicNumerator r) (dyadic_numerator_ne r hr).1
    let c : ℚ_[2]ˣ := N/(H^2*D*Z)
    have hri : 19*(i r)^2 = 1027 := by
      calc
        _ = i ((19 : ℚ_[2])*r^2) := by
          rw [map_mul,map_pow,map_ofNat]
        _ = i 1027 := congrArg i hr
        _ = _ := map_ofNat i _
    have he : e ≠ 0 := s.localA_ne _
    have hQ :
        let Q := quadratic (-30 : LocalClosure dyadicPlace) (-3)
        let W := dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z)
        let W' := dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z)
        graphEvalZero Q (-(C w*qpol P4.V)) (C e*qpol h2) W' /
            (graphEvalInfinity Q W*(32/3)) =
          (-262656*i r-10621440) /
            ((qpol (K:=LocalClosure dyadicPlace) h2).eval 0 ^ 2 *
              (graphEvalInfinity Q W * graphEvalInfinity Q W') * (32/3)) := by
      rw [hw,mul_comm (i r) e]
      exact dyadic_graph_value _ _ _ _ e (i r) he hri
    have hval : dyadicGraphCochain t z = cyclicCochain dyadicPlace w (c : ℚ_[2]) := by
      rw [← commonQuadraticCochain_cyclic]
      unfold dyadicGraphCochain
      dsimp only at hQ hR ⊢
      rw [hQ,hR,hH]
      congr 1
      let n : ℚ_[2] := QuadraticAlgebra.norm R
      let num : ℚ_[2] := dyadicNumerator r
      have hcval : (c : ℚ_[2]) = num / ((↑H : ℚ_[2])^2 * n * (32/3)) := by
        simp only [c,Units.val_div_eq_div_val,Units.val_mul,Units.val_pow_eq_pow_val,N,Units.val_mk0,
          D,Units.coe_map,R',MonoidHom.coe_ofClass,n,num,Z]
      change _ = i (c : ℚ_[2])
      rw [hcval]
      simp only [num,dyadicNumerator,map_sub,map_mul,map_neg,map_ofNat,map_pow,map_div₀]
      rfl
    have h := raw t z ht hz hzn hG
    rw [hval] at h
    have hc : normClass L.radicand c = normClass L.radicand (Units.mk0 L.parameter (A.parameter_ne .minus79 0)) := by
      have heq : Units.mk0 L.parameter (A.parameter_ne .minus79 0) = N₀/Z := Units.ext hparam
      rw [heq,show c = N/(H^2*D*Z) by rfl,_root_.map_div,_root_.map_div,
        norm_denominator_with_square L.radicand D H Z hd]
      exact congrArg (fun x => x/normClass L.radicand Z) hsign
    exact F.compare_normClass L (A.radicand_ne .minus79 0) (A.parameter_ne .minus79 0) w
      (by rw [A.radicand_eq .minus79 0]; exact s.localB_root _) c u h hc
  rcases dyadic_right_ratio A with h|h
  · exact hclass r₀ h₀ h rfl
  · have hr : 19*(-r₀)^2 = 1027 := by simpa only [neg_sq] using h₀
    exact hclass (-r₀) hr (by rw [map_neg,neg_mul]; exact h)
      (dyadic_sign_normClass r₀ h₀).symm

#print axioms LocalBrauerComparison.dyadic_from_graph
end
end Seven.Tower.Pairing
