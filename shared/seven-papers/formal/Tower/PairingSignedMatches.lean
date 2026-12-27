import Tower.SignedLabels
import Tower.PairingTraceCharts
import Tower.PairingGoodAP

namespace Seven.Tower.Pairing
open Ambient RationalSites Signed
noncomputable section

theorem signed_ofSign_witness_irrel (s : PairSeed) (r : Bool) (I : Involutions)
    (h h' : (Signed.eigen s r).Soluble) :
    Signed.ofSign s r I h = Signed.ofSign s r I h' := rfl

/-- This is the output of the published Albanese–Picard formula for the
two signed representatives, with one fixed global correction. The
individual Brauer comparisons are made after obtaining this family. -/
structure SignedAPFormula (s : PairSeed) (I : Involutions)
    (hx : (Signed.eigen s false).Soluble) (hy : (Signed.eigen s true).Soluble)
    (p : (right s.twist).Classes →+ (right s.twist).Classes →+ QmodZ) where
  B : RelativeBrauer
  brauer : LocalBrauerComparison B
  localClass : ∀ v, B.Br v
  sum : p (Signed.ofSign s false I hx) (Signed.ofSign s true I hy) =
    ∑ᶠ v, B.invariant v (localClass v)

/-- Interface for the signed pair used in NeighborCross. The local
trivializers in `hx` and `hy` can be arbitrary. The trace rows are
computed from the checked octic roots and explicit function evaluations. -/
theorem SignedAPFormula.matches_from_representatives
    {s : PairSeed} {I : Involutions}
    {hx : (Signed.eigen s false).Soluble} {hy : (Signed.eigen s true).Soluble}
    {p : (right s.twist).Classes →+ (right s.twist).Classes →+ QmodZ}
    (G : SignedAPFormula s I hx hy p) (A : PairSeed.ChartArithmetic)
    (trace : ∀ i, s.IsTraceChart i →
      let L := (A.charts s).row i
      ∀ m : completion L.place, Seven.Mumford.QPoly.eval m s.halfInput.D = 0 →
        G.brauer.represents L.place (traceGraphCochain s L.place s.halfInput s.traceMultiplier m)
          (G.localClass L.place))
    (other : ∀ i, ¬ s.IsTraceChart i →
      let L := (A.charts s).row i
      Nonempty (CyclicCups G.brauer L (G.localClass L.place)))
    (split : ∀ v, s.SplitAt v → Nonempty (SplitCups G.brauer s v (G.localClass v)))
    (good : ∀ (q : ℕ) [hq : Fact q.Prime], ¬q ∣ s.supportProduct →
      s.SplitAt (finitePlace q hq.out) ∨
      Nonempty (IntegralCups G.brauer q (G.localClass (finitePlace q hq.out)))) :
    Pairing.Matches (A.charts s) G.B (p (Signed.ofSign s false I hx) (Signed.ofSign s true I hy)) := by
  classical
  refine ⟨G.localClass,G.sum,?_,outside_from_cups G.brauer G.localClass split good⟩
  intro i
  by_cases hi : s.IsTraceChart i
  · exact ⟨A.radicand_ne s i,A.parameter_ne s i,s.trace_row_matches G.brauer A i hi
      (G.localClass _) (trace i hi)⟩
  · obtain ⟨E⟩ := other i hi
    exact ⟨E.radicand_ne,E.parameter_ne,E.eq_symbol⟩

#print axioms SignedAPFormula.matches_from_representatives
#print axioms signed_ofSign_witness_irrel
end
end Seven.Tower.Pairing
