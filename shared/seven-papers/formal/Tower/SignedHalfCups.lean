import Tower.PairingSignedGraphMatches
import Tower.PairingPrincipalFunctions

namespace Seven.Tower.Pairing
open Polynomial RationalSites Seven.Mumford LocalBrauerComparison
noncomputable section

/-- Both AP cups on a graph half, evaluated with the original abscissa
and ordinate of the second divisor and the localized global correction. -/
def halfRepresentative (s : PairSeed) (v : Place) (m : completion v) : LocalTwoCochain v :=
  let M := locScalar v m
  let U := qpol (K := LocalClosure v) s.right.U
  let W := halfAbscissa s.halfInput M
  let H := halfOrdinate s.halfInput M (s.localA v)
  let J := s.ordinate true (s.localB v)
  fun g h => halfCups (graphEvalZero U J H W) (graphEvalZero U (-J) H W)
    (graphEvalInfinity U W) (Jacobian.incl v s.correction) (Jacobian.incl v s.correctionConjugate)
    (s.localBits v g) (s.localBits v h)

theorem half_trace (s : PairSeed) (v : Place) (m : completion v) (hs : s ≠ .common85121) :
    halfRepresentative s v m = traceGraphCochain s v s.halfInput s.traceMultiplier m := by
  have h := s.trace_correction_localizes v hs false
  have h' := s.trace_correction_localizes v hs true
  simp only [Bool.false_eq_true,ite_false,ite_true] at h h'
  unfold halfRepresentative traceGraphCochain
  simp only [s.trace_abscissa _ hs,s.trace_ordinate _ _ hs,h,h']

theorem half_common_bit (v : Place) (g : LocalGalois v) :
    PairSeed.common85121.localBits v g =
      (localBit v (PairSeed.common85121.localA v) g,localBit v (PairSeed.common85121.localA v) g) := by
  let s := PairSeed.common85121
  have h : (s.localBits v g).1 = localBit v (s.localA v) g := by
    unfold localBit
    rw [s.localA_action]
    have hn : -s.localA v ≠ s.localA v := neg_ne_self.mpr (s.localA_ne v)
    cases hb : (s.localBits v g).1 <;> simp [hn]
  exact Prod.ext h h

theorem half_common (v : Place) (m : completion v) :
    halfRepresentative .common85121 v m = commonHalfGraphCochain v m := by
  have eq : qpol (K := LocalClosure v) P3.U = quadratic (-22) (-11) := by
    simp [P3,qpol,quadratic,QPoly.eval]
    ring
  let s := PairSeed.common85121
  have hy : s.ordinate true (s.localB v) = C (s.localA v) * qpol P3.V := by
    simp [s,PairSeed.ordinate,PairSeed.source,PairSeed.sourceScale,PairSeed.scale,
      PairSeed.right,PairSeed.localA,PairSeed.localB,PairSeed.a,PairSeed.b]
  have corr : s.correction = 1 ∧ s.correctionConjugate = 1 := by
    simp [s,PairSeed.correction,PairSeed.correctionConjugate,PairSeed.correctionScale,
      PairSeed.correctionConstant]
  dsimp only [s] at hy corr
  funext g h
  unfold halfRepresentative commonHalfGraphCochain commonQuadraticCochain
  simp only [half_common_bit,hy,corr.1,corr.2,map_one,PairSeed.right,eq,
    show PairSeed.common85121.halfInput = input19 from rfl]
  cases hg : localBit v (PairSeed.common85121.localA v) g <;>
    cases hh : localBit v (PairSeed.common85121.localA v) h <;>
      simp [halfCups,bit,cochain]

end
#print axioms half_trace
#print axioms half_common
end Seven.Tower.Pairing
