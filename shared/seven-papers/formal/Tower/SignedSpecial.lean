import Tower.SignedUniversal
import Tower.ExceptionalGlobal
import Tower.FieldCharts

namespace Seven.Tower.Pairing
open RationalSites Primes.Data NeighborPicard Ambient Signed
noncomputable section

variable {V : Isogeny.Concrete} {Kum : Isogeny.KummerTheorem}
  (C : Curves.Charts V Kum) (I : Involutions)

/-- On each rational twist, the polarized pairing agrees, under the
scaling isomorphism, with the AP pairing on the entire Sha group. -/
structure Comparison where
  B : RelativeBrauer
  F : LocalBrauerComparison B
  P : AlgebraicCurveAP F
  A : AlbanesePicard P
  transport : ∀ (d : ℚ) [NeZero d] (x y : (geometric d).Classes),
    (C.p d (NeZero.ne d)).b ((iso I d).push x) ((iso I d).push y) =
      A.pairing (neighborAPCurve d) x y

namespace Comparison
variable {C I} (T : Comparison C I) (s : PairSeed)
  (hx : (eigen s false).Soluble) (hy : (eigen s true).Soluble)

def application : SignedAPFormula s I hx hy (C.p _ s.twist_ne).b := by
  apply T.P.signedFormula
  unfold ofSign
  rw [T.transport]
  let u : IsUnit ((signedAPGraphs s).leftIdeal (neighborAPCurve s.twist) :
      FracIdeal ((neighborAPCurve s.twist).Affine L)) := by
    rw [signed_ap_left_ideal]
    exact s.source_unit false _ (RationalSites.sq _)
  let q : IsUnit ((signedAPGraphs s).rightIdeal (neighborAPCurve s.twist) :
      FracIdeal ((neighborAPCurve s.twist).Affine L)) := by
    rw [signed_ap_right_ideal]
    exact s.source_unit true _ (RationalSites.sq _)
  refine T.A.formula _ _ (signed_ap_global s) u q
    (s.representative false hx) (s.representative true hy) ?_ ?_
  · intro g
    rw [signed_ap_left_class]
    rfl
  · intro g
    rw [signed_ap_right_class]
    rfl

theorem atSplit (v : Place) (hv : s.SplitAt v) :
    Nonempty (SplitCups (T.application s hx hy).brauer s v ((T.application s hx hy).localClass v)) := by
  obtain ⟨a,b,hz,r⟩ := T.A.split _ _ (signed_ap_global s) (signed_ap_sha s hx hy) v hv
  refine ⟨⟨Jacobian.incl v s.correction,Jacobian.incl v s.correctionConjugate,a,b,hz,?_⟩⟩
  have he (g h : LocalGalois v) : Jacobian.incl v
      ((signedAPGraphs s).ε (rational.res v g) (rational.res v h)) =
      cochain (Jacobian.incl v s.correction) (Jacobian.incl v s.correctionConjugate)
        (s.localBits v g) (s.localBits v h) := by
    change Jacobian.incl v (cochain s.correction s.correctionConjugate (s.localBits v g)
      (s.localBits v h)) = _
    rw [cochain,cochain,map_mul,map_zpow₀,map_zpow₀]
  simp only [he] at r
  exact r

end Comparison
end
#print axioms Comparison.application
#print axioms Comparison.atSplit
end Seven.Tower.Pairing
