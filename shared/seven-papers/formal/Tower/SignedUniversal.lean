import Tower.ExceptionalAP

namespace Seven.Tower.Pairing
open Polynomial RationalSites Primes.Data NeighborPicard
noncomputable section

/-- Albanese–Picard formula on a smooth odd quintic with two quadratic
graph divisors. Both sign cycles must already be locally trivial. The
choice of the correcting cochain is made over the global field. -/
structure AlbanesePicard {B : RelativeBrauer} {F : LocalBrauerComparison B}
    (P : AlgebraicCurveAP F) where
  pairing : ∀ C : OddAPCurve, C.coeff.Classes →+ C.coeff.Classes →+ QmodZ
  formula : ∀ (C : OddAPCurve) (D : APGraphPair), D.Global C →
    ∀ (u : IsUnit (D.leftIdeal C : FracIdeal (C.Affine L)))
      (q : IsUnit (D.rightIdeal C : FracIdeal (C.Affine L)))
      (x y : C.coeff.cycles),
    (∀ g, x.val g = if (D.χ g).1 then idealClass (D.leftIdeal C) u else 0) →
    (∀ g, y.val g = if (D.χ g).2 then idealClass (D.rightIdeal C) q else 0) →
    pairing C (C.coeff.cls x) (C.coeff.cls y) =
      ∑ᶠ v, B.invariant v (P.classAt C D v)
  split : ∀ (C : OddAPCurve) (D : APGraphPair), D.Global C → D.Sha C → ∀ v,
    ((∀ g, (D.bitsAt v g).1 = false) ∨ (∀ g, (D.bitsAt v g).2 = false)) →
    ∃ (a : LocalTwoCochain v) (b : LocalGalois v → LocalClosure v),
    ((∀ g, (D.bitsAt v g).1 = false) → ∀ g, b g = 1) ∧
    F.represents v (fun g h =>
      (a g h ^ (bit (D.bitsAt v g).1 * bit (D.bitsAt v h).2)) /
        (b g ^ bit (D.bitsAt v h).2 *
          Jacobian.incl v (D.ε (rational.res v g) (rational.res v h)))) (P.classAt C D v)

end
end Seven.Tower.Pairing
