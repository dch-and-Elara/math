import Tower.SignedSpecial
import Tower.SignedGraph
import Tower.ExceptionalApplication

namespace Seven.Tower.Pairing.Comparison
open RationalSites Primes.Data NeighborPicard Ambient Signed
noncomputable section

variable {V : Isogeny.Concrete} {Kum : Isogeny.KummerTheorem}
  {C : Curves.Charts V Kum} {I : Involutions}
  (T : Comparison C I) (s : PairSeed)
  (hx : (eigen s false).Soluble) (hy : (eigen s true).Soluble)

theorem regular : DivisorRule (T.application s hx hy) where
  half v m u := by
    have hm : Seven.Mumford.QPoly.eval m s.halfInput.D = 0 := by
      apply (locScalar v).injective
      exact (local_qpoly_map v m s.halfInput.D).trans (u.root.trans (map_zero (locScalar v)).symm)
    rw [← apHalf_raw s v m hm]
    exact T.P.formula _ _ (signed_ap_global s) (signed_ap_sha s hx hy) v (apHalf s v m hm)
  split := T.atSplit s hx hy

theorem exceptional : ExceptionalRows (T.application s hx hy) where
  dyadic := (T.application s hx hy).dyadic_from_curveAP T.P (fun _ => rfl)
    PairSeed.checkedChartArithmetic
  at71 := (T.application s hx hy).at71_from_curveAP T.P (fun _ => rfl)

theorem compare (outside : ∀ (s : PairSeed) hx hy, GoodRows (T.application s hx hy)) :
    Curves.AP C I :=
  fun s _ hx hy => ⟨⟨_,T.regular s hx hy,T.exceptional s hx hy,outside s hx hy⟩⟩

end
#print axioms regular
#print axioms exceptional
#print axioms compare
end Seven.Tower.Pairing.Comparison
