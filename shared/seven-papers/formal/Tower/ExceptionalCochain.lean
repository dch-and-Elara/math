import Tower.ExceptionalLocal

namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford RationalSites LocalBrauerComparison Primes.Data
noncomputable section

def correctionAt (s : PairSeed) (v : Place) (g h : LocalGalois v) : LocalClosure v :=
  Jacobian.incl v (s.globalCorrection (rational.res v g) (rational.res v h))

theorem localA_bit (s : PairSeed) (v : Place) (g : LocalGalois v) :
    (s.localBits v g).1 = localBit v (s.localA v) g := by
  unfold localBit
  rw [s.localA_action]
  have hn : -s.localA v ≠ s.localA v := fun h => s.localA_ne v (by linear_combination -h/2)
  cases (s.localBits v g).1 <;> simp [hn]

theorem dyadic_correction_at (g h : LocalGalois dyadicPlace) :
    correctionAt .minus79 dyadicPlace g h =
      if (PairSeed.minus79.localBits dyadicPlace g).1 && (PairSeed.minus79.localBits dyadicPlace h).2
      then 32/3 else 1 := by
  let s := PairSeed.minus79
  have h₁ : s.correction = (32/3 : L) := by
    norm_num [s,PairSeed.correction,PairSeed.correctionConstant,PairSeed.correctionScale]
  have h₂ : s.correctionConjugate = (32/3 : L) := by
    norm_num [s,PairSeed.correctionConjugate,PairSeed.correctionConstant,PairSeed.correctionScale]
  change Jacobian.incl dyadicPlace (cochain s.correction s.correctionConjugate
    (s.localBits dyadicPlace g) (s.localBits dyadicPlace h)) = _
  rw [h₁,h₂]
  cases eg : s.localBits dyadicPlace g with
  | mk a b =>
    cases eh : s.localBits dyadicPlace h with
    | mk c d =>
      cases a <;> cases b <;> cases d <;> norm_num [cochain,epsilon,bit,map_div₀,map_ofNat]

theorem place71_correction_at (g h : LocalGalois exceptional71) :
    correctionAt .common85121 exceptional71 g h = 1 := by
  unfold correctionAt PairSeed.globalCorrection PairSeed.correction PairSeed.correctionConjugate
  simp [PairSeed.correctionConstant,PairSeed.correctionScale,cochain]

theorem place71_same_bits (g : LocalGalois exceptional71) :
    (PairSeed.common85121.localBits exceptional71 g).1 = (PairSeed.common85121.localBits exceptional71 g).2 := rfl

namespace ExceptionalChart
variable {s : PairSeed} {v : Place} (T : ExceptionalChart s v)

def firstValue (b : Bool) : LocalClosure v :=
  graphEvalZero (qpol s.right.U)
    (if b then -s.ordinate true (s.localB v) else s.ordinate true (s.localB v)) T.ordinate T.Wbar

def secondValue : LocalClosure v := graphEvalInfinity (qpol s.right.U) T.W

/-- The two evaluations before quotienting out any local norm. The bit in
    the first evaluation is the action on the second divisor. -/
def rawCochain : LocalTwoCochain v := fun g h =>
  (if (s.localBits v g).1 && (s.localBits v h).2 then T.firstValue (s.localBits v g).2 else 1) /
    ((if (s.localBits v g).2 && (s.localBits v h).2 then T.secondValue else 1) * correctionAt s v g h)

theorem raw_common (e Z : LocalClosure v)
    (hχ : ∀ g, (s.localBits v g).1 = (s.localBits v g).2)
    (he : ∀ g, localBit v e g = (s.localBits v g).1)
    (hc : ∀ g h, correctionAt s v g h =
      if (s.localBits v g).1 && (s.localBits v h).1 then Z else 1) :
    T.rawCochain = commonQuadraticCochain v e (T.firstValue true/(T.secondValue*Z)) := by
  funext g h
  unfold rawCochain commonQuadraticCochain
  rw [he,he,hc,← hχ g,← hχ h]
  cases (s.localBits v g).1 <;> cases (s.localBits v h).1 <;> simp

end ExceptionalChart

set_option maxHeartbeats 1100000 in
theorem dyadic_raw_cochain (A : PairSeed.ChartArithmetic) (t z : QuadTwo) (ht : star t = t) (hz : star z = -z)
    (hG : dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z) *
      dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z) = qpol (K:=LocalClosure dyadicPlace) g2) :
    (dyadicExceptionalChart t z ht hz hG).rawCochain = dyadicGraphCochain t z := by
  let s := PairSeed.minus79
  have hQ : (qpol s.right.U : (LocalClosure dyadicPlace)[X]) = quadratic (-30) (-3) := by
    simp [s,PairSeed.right,P4,qpol,quadratic,QPoly.eval]
    ring
  have hJ : s.ordinate true (s.localB dyadicPlace) = C (s.localB dyadicPlace)*qpol P4.V := by
    simp [s,PairSeed.ordinate,PairSeed.source,PairSeed.right,PairSeed.sourceScale,PairSeed.scale]
  let T := dyadicExceptionalChart t z ht hz hG
  have he (g : LocalGalois dyadicPlace) : localBit dyadicPlace (s.localB dyadicPlace) g =
      (s.localBits dyadicPlace g).1 := (s.localB_bit dyadicPlace g).symm.trans (dyadic_same_bits A g).symm
  have hc (g h : LocalGalois dyadicPlace) : correctionAt s dyadicPlace g h =
      (if (s.localBits dyadicPlace g).1 && (s.localBits dyadicPlace h).1 then 32/3 else 1) := by
    rw [dyadic_correction_at,← dyadic_same_bits A h]
  rw [T.raw_common _ _ (dyadic_same_bits A) he hc,dyadicGraphCochain]
  have hfirst : T.firstValue true = graphEvalZero (quadratic (-30) (-3))
      (-(C (s.localB dyadicPlace)*qpol P4.V)) (C (s.localA dyadicPlace)*qpol h2)
      (dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z)) := by
    change graphEvalZero (qpol s.right.U) (-s.ordinate true (s.localB dyadicPlace)) _ _ = _
    rw [hQ,hJ]
    rfl
  have hsecond : T.secondValue = graphEvalInfinity (quadratic (-30) (-3))
      (dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z)) := by
    change graphEvalInfinity (qpol s.right.U) _ = _
    rw [hQ]
    rfl
  rw [hfirst,hsecond]

set_option maxHeartbeats 1100000 in
theorem place71_raw_cochain (z : Quad71) (hz : star z = -z)
    (hG : place71Abscissa (place71RootMap z) * place71Abscissa (-place71RootMap z) =
      qpol (K:=LocalClosure exceptional71) g71) :
    (place71ExceptionalChart z hz hG).rawCochain = place71GraphCochain z := by
  let s := PairSeed.common85121
  have hQ : (qpol s.right.U : (LocalClosure exceptional71)[X]) = quadratic (-22) (-11) := by
    simp [s,PairSeed.right,P3,qpol,quadratic,QPoly.eval]
    ring
  have hJ : s.ordinate true (s.localB exceptional71) = C (s.localA exceptional71)*qpol P3.V := by
    have hab : s.localB exceptional71 = s.localA exceptional71 := rfl
    simp [hab,s,PairSeed.ordinate,PairSeed.source,PairSeed.right,PairSeed.sourceScale,PairSeed.scale]
  let T := place71ExceptionalChart z hz hG
  have he (g : LocalGalois exceptional71) : localBit exceptional71 (s.localA exceptional71) g =
      (s.localBits exceptional71 g).1 := (localA_bit s exceptional71 g).symm
  have hc (g h : LocalGalois exceptional71) : correctionAt s exceptional71 g h =
      (if (s.localBits exceptional71 g).1 && (s.localBits exceptional71 h).1 then 1 else 1) := by
    rw [place71_correction_at,ite_self]
  rw [T.raw_common _ _ place71_same_bits he hc,mul_one,place71GraphCochain]
  have hfirst : T.firstValue true = graphEvalZero (quadratic (-22) (-11))
      (-(C (s.localA exceptional71)*qpol P3.V)) (C (s.localA exceptional71)*qpol h71)
      (place71Abscissa (-place71RootMap z)) := by
    change graphEvalZero (qpol s.right.U) (-s.ordinate true (s.localB exceptional71)) _ _ = _
    rw [hQ,hJ]
    rfl
  have hsecond : T.secondValue = graphEvalInfinity (quadratic (-22) (-11))
      (place71Abscissa (place71RootMap z)) := by
    change graphEvalInfinity (qpol s.right.U) _ = _
    rw [hQ]
    rfl
  rw [hfirst,hsecond]

#print axioms dyadic_raw_cochain
#print axioms place71_raw_cochain
end
end Seven.Tower.Pairing
