import Tower.PairingLocalComparison
import Tower.NeighborLifts

namespace Seven.Tower.Pairing
open Seven.Descent Seven.Descent.Global Seven.Tower.Norm Seven.Tower.Dual
noncomputable section

/-- This wrapper keeps the two marked classes unchanged in the plane
and returns the label equations used by `Old.CrossData`. -/
theorem cross_for_marked {A : Type} [AddCommGroup A] {r : ℕ}
    (N : RationalExact A r) (e : N.H ≃+ Additive (Sq F)) (s : PairSeed)
    (x y : A) (hx : marked N e s.left x) (hy : marked N e s.right y)
    {B : RelativeBrauer} (F : LocalBrauerComparison B) (u : ∀ v, B.Br v)
    (pair : A →+ A →+ QmodZ) (alt : ∀ x, pair x x = 0)
    (formula : pair x y = ∑ᶠ v, B.invariant v (u v))
    (computed : ∀ i, let row := (PairSeed.checkedChartArithmetic.charts s).row i
      Nonempty (CyclicCups F row (u row.place)))
    (split : ∀ v, s.SplitAt v → Nonempty (SplitCups F s v (u v)))
    (good : ∀ (p : ℕ) [hp : Fact p.Prime], ¬p ∣ s.supportProduct →
      s.SplitAt (finitePlace p hp.out) ∨ Nonempty (IntegralCups F p (u (finitePlace p hp.out)))) :
    ∃ C : Plane.Cross A QmodZ, C.pair = pair ∧
      inc N C.x = N.δ (e.symm (Additive.ofMul (cl (label s.left)))) ∧
      inc N C.y = N.δ (e.symm (Additive.ofMul (cl (label s.right)))) :=
  ⟨cross_for_seed s F u pair alt x y hx.1 hy.1 formula computed split good,rfl,hx.2,hy.2⟩

#print axioms cross_for_marked
end
end Seven.Tower.Pairing
