import Tower.PairingRepresentatives
import Tower.PairingTwist
import Tower.DualLabels

namespace Seven.Tower.Pairing
open Seven.Descent Seven.Descent.Global Seven.Mumford
noncomputable section

/-!
For the label comparison start with the rational graph `(U,Y-V)` on
`Y² = -P.A*f(X)` and base it at the unique rational infinity. Take a
geometric half in that auxiliary Jacobian. Stoll, *Implementing 2-descent
for Jacobians of hyperelliptic curves*, §4, computes the Kummer class by
evaluating the monic abscissa on the root algebra. The transformation
`(X,Y) ↦ (dX,d²Y)` has `d = -P.A ≠ 0`. The quartic evaluation is
`d² * U(theta .B)`. The lemma below removes exactly this square factor.
The abscissas avoid both the rational branch and the other roots by
`branch_support`. The unique infinity permits degree-zero normalization.

For `P = s.source right`, transport from the auxiliary curve by multiplying
the ordinate by `root (s.radicand right) * s.sourceScale right`.
`PairSeed.source_transport` checks the target twist. Use
`PairSeed.sourcePoint` for the resulting divisor class, `sourcePoint_action`
for its character, and `twisted_kummer` to compare the two Kummer
cocycles of the chosen geometric half. The boundary term disappears in
the Jacobian cohomology group, leaving `signCochain` with this source.
`toTwistedNeighbor` transports this representative to the coefficient
model of `Ambient.right`. For the AP formula the right graph uses
`(0,0)` as base point instead of infinity. `branch_at_zero` and the
infinity chart give `div(X) = 2(0,0) - 2 infinity`, so this has the same
Jacobian class as the Kummer normalization.

For the initial seeds the source pairs are `(P2,P4)`, `(P1,P3)`,
`(P1,P2)` in that order. The 3617 supplement also uses `(P1,P2)`.
The factor `1/13` on the right ordinate in the positive cases changes
the transport, while its abscissa and the projected label are still P2.
Use `false` for `s.left` and `true` for `s.right`.

Stoll §4: https://www.impan.pl/shop/publication/transaction/download/product/83397
-/

theorem PairSeed.monic_source_label (s : PairSeed) (right : Bool) (d : ℚ) :
    let P := s.source right
    let D := algebraMap ℚ (K .B) d
    let x := theta .B
    let u := algebraMap ℚ (K .B) P.U[1]!
    let v := algebraMap ℚ (K .B) P.U[0]!
    (D*x)^2 + (D*u)*(D*x) + D^2*v = D^2 * Dual.label P := by
  change _ = _
  have he : Dual.label (s.source right) =
      (theta .B)^2 + (algebraMap ℚ (K .B) (s.source right).U[1]!)*(theta .B) +
        algebraMap ℚ (K .B) (s.source right).U[0]! := by
    cases s <;> cases right <;>
      norm_num [Dual.label,PairSeed.source,PairSeed.left,PairSeed.right,P1,P2,P3,P4,QPoly.eval] <;> ring
  rw [he]
  ring

theorem PairSeed.monic_source_squareclass (s : PairSeed) (right : Bool) (d : ℚ) (hd : d ≠ 0) :
    cl ((algebraMap ℚ (K .B) d)^2 * Dual.label (s.source right)) =
      cl (Dual.label (s.source right)) := by
  by_cases h : Dual.label (s.source right) = 0
  · simp [h]
  · have hd' : algebraMap ℚ (K .B) d ≠ 0 := (_root_.map_ne_zero _).mpr hd
    rw [cl_mul (pow_ne_zero 2 hd') h, (cl_eq _).mpr (IsSquare.sq _), one_mul]

#print axioms PairSeed.monic_source_label
#print axioms PairSeed.monic_source_squareclass
end
end Seven.Tower.Pairing
