import Tower.PairingExceptionalEmbedding
import Tower.PairingNormTransport
import Tower.PairingGoodAP

namespace Seven.Tower.Pairing
open Polynomial RationalSites Seven.Mumford LocalBrauerComparison
noncomputable section

local instance chartComparePrime71 : Fact (Nat.Prime 71) := ⟨by decide⟩
local instance chartCompareField71 : Fact (∀ r : ℚ_[71], r^2 ≠ 85121 + 0*r) := quadratic71
local instance chartCompareCharZero71 : CharZero Quad71 := Algebra.charZero_of_charZero ℚ_[71] Quad71
local instance chartCompareBase71 : Algebra (completion exceptional71) Quad71 := by
  change Algebra ℚ_[71] Quad71
  infer_instance

def place71GraphCochain (z : Quad71) : LocalTwoCochain exceptional71 :=
  let s := PairSeed.common85121
  let Q := quadratic (-22 : LocalClosure exceptional71) (-11)
  let W := place71Abscissa (place71RootMap z)
  let W' := place71Abscissa (-place71RootMap z)
  let e := s.localA exceptional71
  commonQuadraticCochain exceptional71 e
    (graphEvalZero Q (-(C e*qpol P3.V)) (C e*qpol h71) W' / graphEvalInfinity Q W)

private theorem place71_R_ne (z : Quad71)
    (hG : place71Abscissa (place71RootMap z) * place71Abscissa (-place71RootMap z) =
      qpol (K:=LocalClosure exceptional71) g71) :
    graphEvalInfinity (quadratic (-22 : Quad71) (-11)) (place71Abscissa z) ≠ 0 := by
  intro h
  have hmap := (graphEvalInfinity_map place71RootMap.toRingHom (quadratic (-22 : Quad71) (-11))
    (place71Abscissa z)).trans (by rw [h,map_zero])
  rw [place71_abscissa_map] at hmap
  simp [quadratic,map_ofNat] at hmap
  have hQ : qpol (K:=LocalClosure exceptional71) P3.U = quadratic (-22) (-11) := by
    simp [P3,qpol,quadratic,QPoly.eval]
    ring
  have hW : (place71Abscissa (place71RootMap z)).Monic := quadratic_monic _ _
  have h₀ : (qpol (K:=LocalClosure exceptional71) g71).eval 0 ≠ 0 := by
    rw [← show aeval (R:=LocalClosure exceptional71) (0:LocalClosure exceptional71)
      (qpol g71) = (qpol g71).eval 0 by simp,aeval_qpol]
    norm_num [g71,QPoly.eval]
  have hn := graph_eval_ne_of_factor hW hG h₀ (Q:=qpol P3.U)
    (fun x hx => by rw [aeval_qpol]; exact (place71_support x hx).2.2.1)
  rw [hQ] at hn
  exact hn (by simpa [quadratic,neg_mul,map_ofNat] using hmap)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The common-character exceptional row at 71. The two factors used by
the actual function are conjugate in the fixed local closure. Their
denominator is therefore the norm of the actual second cup evaluation. -/
theorem LocalBrauerComparison.place71_from_graph {B : RelativeBrauer} (F : LocalBrauerComparison B)
    (A : PairSeed.ChartArithmetic)
    (u : B.Br exceptional71)
    (raw : ∀ z : Quad71, star z = -z → z ≠ 0 →
      place71Abscissa (place71RootMap z) * place71Abscissa (-place71RootMap z) =
        qpol (K:=LocalClosure exceptional71) g71 →
      F.represents exceptional71 (place71GraphCochain z) u) :
    u = B.symbol ((A.charts .common85121).row 1)
      (A.radicand_ne .common85121 1) (A.parameter_ne .common85121 1) := by
  obtain ⟨z,hz,hzn,hG⟩ := place71_local_factors
  let L := (A.charts .common85121).row 1
  let e := PairSeed.common85121.localA exceptional71
  let R := graphEvalInfinity (quadratic (-22 : Quad71) (-11)) (place71Abscissa z)
  let H : (completion exceptional71)ˣ := Units.mk0 (2142/125) (by norm_num)
  let R' : Quad71ˣ := Units.mk0 R (place71_R_ne z hG)
  let D : (completion exceptional71)ˣ := Units.map QuadraticAlgebra.norm R'
  let n0 : completion exceptional71 := -9936764928/15625
  let N : (completion exceptional71)ˣ := Units.mk0 n0 (A.parameter_ne .common85121 1)
  let c : (completion exceptional71)ˣ := N/(H^2*D)
  have hR := place71_eval_denominator_norm z hz
  have hQ :
      let Q := quadratic (-22 : LocalClosure exceptional71) (-11)
      let W := place71Abscissa (place71RootMap z)
      let W' := place71Abscissa (-place71RootMap z)
      graphEvalZero Q (-(C e*qpol P3.V)) (C e*qpol h71) W' / graphEvalInfinity Q W =
        (-9936764928/15625) /
          ((qpol (K:=LocalClosure exceptional71) h71).eval 0 ^ 2 *
            (graphEvalInfinity Q W * graphEvalInfinity Q W')) := by
    exact place71_graph_value _ _ _ _ e (PairSeed.common85121.localA_ne _)
  have hH : (qpol (K:=LocalClosure exceptional71) h71).eval 0 =
      algebraMap (completion exceptional71) (LocalClosure exceptional71) (H : completion exceptional71) := by
    simp [qpol,h71,QPoly.eval,Polynomial.algebraMap_eq,H,map_div₀,map_ofNat]
  have hval : place71GraphCochain z = cyclicCochain exceptional71 e (c : completion exceptional71) := by
    rw [← commonQuadraticCochain_cyclic]
    unfold place71GraphCochain
    dsimp only at hQ hR ⊢
    rw [hQ,hR,hH]
    congr 1
    let n : completion exceptional71 := QuadraticAlgebra.norm R
    have hcval : (c : completion exceptional71) = n0/(↑H^2*n) := by
      simp only [c,Units.val_div_eq_div_val,Units.val_mul,Units.val_pow_eq_pow_val,N,Units.val_mk0,
        D,Units.coe_map,R',MonoidHom.coe_ofClass,n]
    rw [hcval]
    rw [map_div₀,map_mul,map_pow]
    congr 1
    change (-9936764928/15625 : LocalClosure exceptional71) =
      algebraMap (completion exceptional71) (LocalClosure exceptional71) (-9936764928/15625)
    simp [map_div₀,map_ofNat]
  have h := raw z hz hzn hG
  rw [hval] at h
  have hn : normClass L.radicand c = normClass L.radicand N := by
    letI : CommGroup ((completion L.place)ˣ ⧸ normSubgroup L.radicand) :=
      QuotientGroup.Quotient.commGroup (normSubgroup L.radicand)
    unfold c
    rw [_root_.map_div,map_mul,map_pow,normClass_square]
    have hD : normClass L.radicand D = 1 := (QuotientGroup.eq_one_iff _).2 ⟨R',rfl⟩
    rw [hD,mul_one,div_one]
  exact F.compare_normClass L (A.radicand_ne .common85121 1)
    (A.parameter_ne .common85121 1) e (PairSeed.common85121.localA_square exceptional71) c u h hn

#print axioms LocalBrauerComparison.place71_from_graph
end
end Seven.Tower.Pairing
