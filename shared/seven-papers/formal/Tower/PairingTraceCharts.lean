import Tower.PairingTraceValues

namespace Seven.Tower.Pairing
open RationalSites Seven.Mumford Polynomial
noncomputable section

namespace PairSeed

def traceData : PairSeed → ScalarData
  | .minus79 => data1027
  | _ => data19

def traceMultiplier : PairSeed → ℚ
  | .positive85121 => 85121
  | .positive3617 => 3617
  | _ => 1

def IsTraceChart : PairSeed → Fin 3 → Prop
  | .minus79,i => i ≠ 0
  | .common85121,_ => False
  | _,_ => True

theorem traceChecks (s : PairSeed) : ScalarChecks s.halfInput s.traceData := by
  cases s
  · exact scalar1027_checked
  all_goals exact scalar19_checked

theorem traceRadicands (s : PairSeed) (hs : s ≠ .common85121) :
    s.a = s.traceMultiplier*s.halfInput.a ∧ s.b = s.traceMultiplier*s.halfInput.b := by
  cases s <;> first | contradiction | rfl | norm_num [a,b,traceMultiplier,halfInput,input1027,input19]

theorem traceMultiplier_ne (s : PairSeed) : s.traceMultiplier ≠ 0 :=
  by cases s <;> norm_num [traceMultiplier]

private theorem trace_constants (s : PairSeed) (hs : s ≠ .common85121) :
    s.halfInput.z0 = s.correctionConstant ∧
      s.halfInput.z1 / s.traceMultiplier = s.correctionScale := by
  cases s <;> first | contradiction | norm_num [halfInput,input1027,input19,traceMultiplier,
    correctionConstant,correctionScale]

theorem trace_correction_localizes (s : PairSeed) (v : Place) (hs : s ≠ .common85121) (bar : Bool) :
    traceCorrection s v s.halfInput s.traceMultiplier bar =
      Jacobian.incl v (if bar then s.correctionConjugate else s.correction) := by
  obtain ⟨h₁,h₂⟩ := s.trace_constants hs
  have he : Jacobian.incl v (root s.a * root s.b) = s.localA v*s.localB v := by
    simp [localA,localB]
  have hscale : traceOmega s v s.traceMultiplier * algebraMap ℚ (LocalClosure v) s.halfInput.z1 =
      algebraMap ℚ (LocalClosure v) s.correctionScale * (s.localA v*s.localB v) := by
    rw [← h₂,map_div₀]
    unfold traceOmega
    simp only [div_eq_mul_inv]
    ring
  cases bar <;> simp only [traceCorrection,h₁,ite_true,Bool.false_eq_true,ite_false,neg_mul,
    correction,correctionConjugate,map_add,map_neg,map_mul,AlgHom.commutes,he,hscale,sub_eq_add_neg]

local instance tracePrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance tracePrime19 : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance tracePrime79 : Fact (Nat.Prime 79) := ⟨by decide⟩
local instance tracePrime85121 : Fact (Nat.Prime 85121) := ⟨Seed.seed85121.1⟩
local instance tracePrime3617 : Fact (Nat.Prime 3617) := ⟨Seed.seed3617.1⟩

private theorem trace13or19 {p : ℕ} [Fact p.Prime] (m : ℤ_[p]) (hm : aeval m Seed.f1027 = 0) :
    QPoly.eval (m : ℚ_[p]) octic1027 = 0 ∧
    QPoly.eval (m : ℚ_[p]) scalarC1027 = (↑(aeval m Seed.n1027) : ℚ_[p])/Seed.d1027 := by
  refine ⟨?_,(half1027_padic m hm).2.2.2⟩
  rw [octic1027_eval,aeval_padic,hm,PadicInt.coe_zero]

private theorem tracePositive {p : ℕ} [Fact p.Prime] (m : ℤ_[p]) (hm : aeval m Seed.octicPoly = 0) :
    QPoly.eval (m : ℚ_[p]) octic19 = 0 ∧
    QPoly.eval (m : ℚ_[p]) scalarC19 = (↑(aeval m Seed.numCPoly) : ℚ_[p])/Seed.denC := by
  refine ⟨?_,(half19_padic m hm).2.2.2.1⟩
  rw [octic19_eval,aeval_padic,hm,PadicInt.coe_zero]

private theorem traceReal (m : ℝ) (hm : Seed.realF m = 0) :
    QPoly.eval m octic19 = 0 ∧ QPoly.eval m scalarC19 = Seed.realNum m / Seed.denC :=
  ⟨(real19_eval m).1.trans hm,(real19_eval m).2⟩

set_option maxHeartbeats 850000 in
/-- Every trace row uses the same embedded octic root for the local half
and for the already computed cyclic scalar. -/
theorem trace_chart (A : ChartArithmetic) (s : PairSeed) (i : Fin 3) (hi : s.IsTraceChart i) :
    let L := (A.charts s).row i
    ∃ m : completion L.place,
      QPoly.eval m s.halfInput.D = 0 ∧ L.parameter = QPoly.eval m s.traceData.Cvalue := by
  cases s <;> fin_cases i
  · exact (hi rfl).elim
  · exact ⟨(A.slope13 : ℚ_[13]),(trace13or19 _ A.root13).1,(trace13or19 _ A.root13).2.symm⟩
  · exact ⟨(A.slope19 : ℚ_[19]),(trace13or19 _ A.root19).1,(trace13or19 _ A.root19).2.symm⟩
  · exact hi.elim
  · exact hi.elim
  · exact hi.elim
  · exact ⟨(A.slope79 : ℚ_[79]),(tracePositive _ A.root79).1,(tracePositive _ A.root79).2.symm⟩
  · exact ⟨A.slopeReal,(traceReal _ A.rootReal).1,(traceReal _ A.rootReal).2.symm⟩
  · exact ⟨(A.slope85121 : ℚ_[85121]),(tracePositive _ A.root85121).1,
      (tracePositive _ A.root85121).2.symm⟩
  · exact ⟨(A.supplementSlope79 : ℚ_[79]),(tracePositive _ A.supplementRoot79).1,
      (tracePositive _ A.supplementRoot79).2.symm⟩
  · exact ⟨A.supplementSlopeReal,(traceReal _ A.supplementRootReal).1,
      (traceReal _ A.supplementRootReal).2.symm⟩
  · exact ⟨(A.slope3617 : ℚ_[3617]),(tracePositive _ A.root3617).1,(tracePositive _ A.root3617).2.symm⟩

theorem trace_row_matches {B : RelativeBrauer} (F : LocalBrauerComparison B)
    (A : ChartArithmetic) (s : PairSeed) (i : Fin 3) (hi : s.IsTraceChart i)
    (u : B.Br ((A.charts s).row i).place)
    (raw : let L := (A.charts s).row i
      ∀ m : completion L.place, QPoly.eval m s.halfInput.D = 0 →
        F.represents L.place (traceGraphCochain s L.place s.halfInput s.traceMultiplier m) u) :
    let L := (A.charts s).row i
    u = B.symbol L (A.radicand_ne s i) (A.parameter_ne s i) := by
  have hne : s ≠ .common85121 := by rintro rfl; exact hi
  obtain ⟨m,hm,hparam⟩ := s.trace_chart A i hi
  obtain ⟨ha,hb⟩ := s.traceRadicands hne
  exact F.from_graph_trace s _ (A.radicand_ne s i) (A.parameter_ne s i) (A.radicand_eq s i)
    s.halfInput s.traceData s.traceChecks s.traceMultiplier s.traceMultiplier_ne ha hb m hm hparam u
    (raw m hm)

theorem trace_abscissa (s : PairSeed) {K : Type*} [Field K] [Algebra ℚ K] (m : K)
    (hs : s ≠ .common85121) :
    BPoly.specialize m s.halfInput.otherU = qpol s.right.U := by
  cases s <;> first | contradiction | rw [← specialize_lift]; rfl

theorem trace_ordinate (s : PairSeed) {K : Type} [Field K] [Algebra ℚ K] (m w : K)
    (hs : s ≠ .common85121) :
    C w * BPoly.specialize m s.halfInput.otherV = s.ordinate true w := by
  cases s with
  | common85121 => exact (hs rfl).elim
  | minus79 =>
    rw [show PairSeed.minus79.halfInput.otherV = BPoly.lift P4.V from rfl]
    rw [specialize_lift]
    simp [ordinate,source,sourceScale,right,scale]
  | positive85121 | positive3617 =>
    simp only [ordinate,sourceScale,source,right,ite_true,halfInput,input19]
    unfold BPoly.specialize
    rw [BPoly.eval_scale,BPoly.eval_lift,QPoly.eval_singleton,IsScalarTower.algebraMap_apply ℚ K K[X],
      Polynomial.algebraMap_eq,← mul_assoc,← map_mul]
    rfl

end PairSeed

#print axioms PairSeed.trace_chart
#print axioms PairSeed.trace_ordinate
#print axioms PairSeed.trace_row_matches
end
end Seven.Tower.Pairing
