import Tower.PairingExceptionalValues
import Tower.PairingGoodAP
import Tower.PairingNormTransport
import Tower.PairingTraceValues

namespace Seven.Tower.Pairing
open RationalSites Polynomial Seven.Mumford LocalBrauerComparison
noncomputable section

def commonHalfGraphCochain (v : Place) (m : completion v) : LocalTwoCochain v :=
  let e := PairSeed.common85121.localA v
  let M := locScalar v m
  let W := halfAbscissa input19 M
  let Q := quadratic (-22 : LocalClosure v) (-11)
  commonQuadraticCochain v e (graphEvalZero Q (-(C e*qpol P3.V)) (halfOrdinate input19 M e) W /
    graphEvalInfinity Q W)

/-- At a half place of the common character, the second evaluation and
the first denominator give the same base-field scalar. Their product is
a square. The numerator is the checked (L_-) polynomial. -/
theorem LocalBrauerComparison.common_half_from_graph {B : RelativeBrauer} (F : LocalBrauerComparison B)
    (S : LocalSymbol) (h₁ : S.radicand ≠ 0) (h₂ : S.parameter ≠ 0)
    (hr : S.radicand = algebraMap ℚ (completion S.place) PairSeed.common85121.a)
    (m : completion S.place) (hm : QPoly.eval m octic19 = 0)
    (hparam : S.parameter = QPoly.eval m scalarL)
    (u : B.Br S.place) (raw : F.represents S.place (commonHalfGraphCochain S.place m) u) :
    u = B.symbol S h₁ h₂ := by
  let v := S.place
  let e := PairSeed.common85121.localA v
  let i := locScalar v
  let M := i m
  let w0 := QPoly.eval m input19.wConstant
  let w1 := QPoly.eval m input19.wLinear
  let Q := quadratic (-22 : completion v) (-11)
  let W := quadratic w1 w0
  let R := graphEvalInfinity Q W
  have hW : halfAbscissa input19 M = W.map i.toRingHom := by
    rw [half_abscissa_eq]
    have hW1 := local_qpoly_map v m input19.wLinear
    have hW0 := local_qpoly_map v m input19.wConstant
    change i w1 = QPoly.eval M input19.wLinear at hW1
    change i w0 = QPoly.eval M input19.wConstant at hW0
    rw [← hW1,← hW0]
    simp [W,quadratic]
  have hQ : Q.map i.toRingHom = quadratic (-22 : LocalClosure v) (-11) := by
    simp [Q,quadratic,map_ofNat]
  have hR : graphEvalInfinity (quadratic (-22 : LocalClosure v) (-11))
      (halfAbscissa input19 M) = i R := by
    rw [hW,← hQ]
    exact graphEvalInfinity_map i.toRingHom Q W
  have hg := support19_at_root m hm
  have hs := half_chart_of_support input19 m [BPoly.lift P2.U,BPoly.lift P3.U]
    (fun p hp => hg p (List.mem_append_left _ hp))
  obtain ⟨_,hw0,hh0,_,hres⟩ := hs
  have hQ' : BPoly.specialize m (BPoly.lift P3.U) = Q := by
    simp [Q,quadratic,specialize_lift,qpol,P3,QPoly.eval]
    ring
  have hres' := hres (BPoly.lift P3.U) (by simp)
  rw [hQ'] at hres'
  have hRN : R ≠ 0 := by
    have h0 : W.eval 0 = w0 := by simp [W,quadratic]
    exact div_ne_zero hres' (pow_ne_zero 2 (h0.symm ▸ hw0))
  have hm' : QPoly.eval M octic19 = 0 := by rw [← local_qpoly_map v m,hm,map_zero]
  let Qv := quadratic (-22 : LocalClosure v) (-11)
  let Wv := halfAbscissa input19 M
  have hval :
      graphEvalZero Qv (-(C e*qpol P3.V)) (halfOrdinate input19 M e) Wv / graphEvalInfinity Qv Wv =
      QPoly.eval M scalarL / ((BPoly.specialize M input19.h).eval 0^2 * (graphEvalInfinity Qv Wv)^2) := by
    unfold Wv Qv
    rw [half_abscissa_eq,halfOrdinate]
    exact common_half_value M _ _ e (PairSeed.common85121.localA_ne v) hm'
  dsimp only [Qv,Wv] at hval
  rw [hR,evaluate_specialize_zero,← local_qpoly_map v m,← local_qpoly_map v m,← hparam] at hval
  let H := Units.mk0 (QPoly.eval m input19.h0) hh0
  let R' := Units.mk0 R hRN
  let c := Units.mk0 S.parameter h₂ / (H^2*R'^2)
  have form : commonHalfGraphCochain v m = cyclicCochain v e (c : completion v) := by
    rw [← commonQuadraticCochain_cyclic]
    unfold commonHalfGraphCochain
    change commonQuadraticCochain v e _ = _
    rw [hR,hval]
    congr 1
    simp [c,H,R',map_div₀,map_mul,map_pow]
    rfl
  rw [form] at raw
  have he : e^2 = algebraMap (completion v) (LocalClosure v) S.radicand := by
    rw [hr]
    exact PairSeed.common85121.localA_square v
  exact F.compare_normClass S h₁ h₂ e he c u raw (by
    letI : CommGroup ((completion v)ˣ ⧸ normSubgroup S.radicand) :=
      QuotientGroup.Quotient.commGroup (normSubgroup S.radicand)
    simp only [c,_root_.map_div,map_mul,map_pow,normClass_square,one_mul,div_one])

#print axioms LocalBrauerComparison.common_half_from_graph

local instance commonHalfPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance commonHalfPrime85121 : Fact (Nat.Prime 85121) := ⟨Seed.seed85121.1⟩

private theorem common_half_padic {p : ℕ} [Fact p.Prime] (m : ℤ_[p]) (hm : aeval m Seed.octicPoly = 0) :
    QPoly.eval (m : ℚ_[p]) octic19 = 0 ∧
    QPoly.eval (m : ℚ_[p]) scalarL = (↑(aeval m Seed.numLPoly) : ℚ_[p])/Seed.denL := by
  refine ⟨?_,(half19_padic m hm).2.2.2.2⟩
  rw [octic19_eval,aeval_padic,hm,PadicInt.coe_zero]

theorem common_half_chart (A : PairSeed.ChartArithmetic) (i : Fin 3) (hi : i ≠ 1) :
    let L := (A.charts .common85121).row i
    ∃ m : completion L.place, QPoly.eval m octic19 = 0 ∧
      L.parameter = QPoly.eval m scalarL := by
  fin_cases i
  · exact ⟨(A.slope3 : ℚ_[3]),(common_half_padic _ A.root3).1,
      (common_half_padic _ A.root3).2.symm⟩
  · exact (hi rfl).elim
  · exact ⟨(A.slope85121 : ℚ_[85121]),(common_half_padic _ A.root85121).1,
      (common_half_padic _ A.root85121).2.symm⟩

#print axioms common_half_chart
end
end Seven.Tower.Pairing
