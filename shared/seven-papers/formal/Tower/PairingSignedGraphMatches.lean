import Tower.PairingSignedMatches
import Tower.PairingCommonHalfComparison
import Tower.PairingPlace71Comparison
import Tower.PairingDyadicComparison

namespace Seven.Tower.Pairing
open Ambient Signed RationalSites LocalBrauerComparison Seven.Mumford
noncomputable section

/-- The AP output needed at the computed places consists of raw evaluations
of the displayed functions, with their original denominators. All numerical
comparisons of these cochains are made by the theorems below. -/
structure SignedGraphRepresentatives
    {s : PairSeed} {I : Involutions}
    {hx : (Signed.eigen s false).Soluble} {hy : (Signed.eigen s true).Soluble}
    {p : (right s.twist).Classes →+ (right s.twist).Classes →+ QmodZ}
    (G : SignedAPFormula s I hx hy p) (A : PairSeed.ChartArithmetic) where
  trace : ∀ i, s.IsTraceChart i →
    let L := (A.charts s).row i
    ∀ m : completion L.place, QPoly.eval m s.halfInput.D = 0 →
      G.brauer.represents L.place (traceGraphCochain s L.place s.halfInput s.traceMultiplier m)
        (G.localClass L.place)
  dyadic : s = .minus79 → ∀ t z : QuadTwo, star t = t → star z = -z → z ≠ 0 →
    dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z) *
        dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z) = qpol (K:=LocalClosure dyadicPlace) g2 →
    G.brauer.represents dyadicPlace (dyadicGraphCochain t z) (G.localClass dyadicPlace)
  at71 : s = .common85121 → ∀ z : Quad71, star z = -z → z ≠ 0 →
    place71Abscissa (place71RootMap z) * place71Abscissa (-place71RootMap z) =
      qpol (K:=LocalClosure exceptional71) g71 →
    G.brauer.represents exceptional71 (place71GraphCochain z) (G.localClass exceptional71)
  commonHalf : s = .common85121 → ∀ i : Fin 3, i ≠ 1 →
    let L := (A.charts s).row i
    ∀ m : completion L.place, QPoly.eval m octic19 = 0 →
      G.brauer.represents L.place (commonHalfGraphCochain L.place m) (G.localClass L.place)

namespace SignedGraphRepresentatives
variable {s : PairSeed} {I : Involutions}
  {hx : (Signed.eigen s false).Soluble} {hy : (Signed.eigen s true).Soluble}
  {p : (right s.twist).Classes →+ (right s.twist).Classes →+ QmodZ}
  {G : SignedAPFormula s I hx hy p} {A : PairSeed.ChartArithmetic}

theorem row (H : SignedGraphRepresentatives G A) (i : Fin 3) :
    let L := (A.charts s).row i
    G.localClass L.place = G.B.symbol L (A.radicand_ne s i) (A.parameter_ne s i) := by
  classical
  by_cases h : s.IsTraceChart i
  · exact s.trace_row_matches G.brauer A i h (G.localClass _) (H.trace i h)
  · cases s with
    | positive85121 => exact (h trivial).elim
    | positive3617 => exact (h trivial).elim
    | minus79 =>
      have hi : i = 0 := not_ne_iff.mp h
      subst i
      exact G.brauer.dyadic_from_graph A _ (H.dyadic rfl)
    | common85121 =>
      by_cases hi : i = 1
      · subst i
        exact G.brauer.place71_from_graph A _ (H.at71 rfl)
      · obtain ⟨m,hm,hparam⟩ := common_half_chart A i hi
        exact G.brauer.common_half_from_graph _ (A.radicand_ne .common85121 i)
          (A.parameter_ne .common85121 i) (A.radicand_eq .common85121 i)
          m hm hparam _ (H.commonHalf rfl i hi m hm)

/-- All computed places are discharged from the untransformed graph
cochains. The exterior places use local split or integral representatives
of the same AP class. -/
theorem toMatches (H : SignedGraphRepresentatives G A)
    (split : ∀ v, s.SplitAt v → Nonempty (SplitCups G.brauer s v (G.localClass v)))
    (good : ∀ (q : ℕ) [hq : Fact q.Prime], ¬q ∣ s.supportProduct →
      s.SplitAt (finitePlace q hq.out) ∨
      Nonempty (IntegralCups G.brauer q (G.localClass (finitePlace q hq.out)))) :
    Pairing.Matches (A.charts s) G.B (p (Signed.ofSign s false I hx) (Signed.ofSign s true I hy)) :=
  ⟨G.localClass,G.sum,fun i => ⟨A.radicand_ne s i,A.parameter_ne s i,H.row i⟩,
    outside_from_cups G.brauer G.localClass split good⟩

theorem existsMatches (H : SignedGraphRepresentatives G A)
    (split : ∀ v, s.SplitAt v → Nonempty (SplitCups G.brauer s v (G.localClass v)))
    (good : ∀ (q : ℕ) [hq : Fact q.Prime], ¬q ∣ s.supportProduct →
      s.SplitAt (finitePlace q hq.out) ∨
      Nonempty (IntegralCups G.brauer q (G.localClass (finitePlace q hq.out)))) :
    ∃ (C : s.Charts) (B : RelativeBrauer),
      Pairing.Matches C B (p (Signed.ofSign s false I hx) (Signed.ofSign s true I hy)) :=
  ⟨A.charts s,G.B,H.toMatches split good⟩

end SignedGraphRepresentatives

#print axioms SignedGraphRepresentatives.row
#print axioms SignedGraphRepresentatives.existsMatches
end
end Seven.Tower.Pairing
