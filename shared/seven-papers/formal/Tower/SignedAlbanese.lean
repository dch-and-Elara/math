import Tower.SignedFour

namespace Seven.Tower.Pairing
open Ambient Signed RationalSites LocalBrauerComparison Seven.Mumford
noncomputable section

variable {s : PairSeed} {I : Involutions}
  {hx : (Signed.eigen s false).Soluble} {hy : (Signed.eigen s true).Soluble}
  {p : Signed.Pair s.twist} (G : SignedAPFormula s I hx hy p)

structure ExceptionalRows : Prop where
  dyadic : s = .minus79 → ∀ t z : QuadTwo, star t = t → star z = -z → z ≠ 0 →
    dyadicAbscissa (dyadicRootMap t) (dyadicRootMap z) *
        dyadicAbscissa (dyadicRootMap t) (-dyadicRootMap z) = qpol (K:=LocalClosure dyadicPlace) g2 →
    G.brauer.represents dyadicPlace (dyadicGraphCochain t z) (G.localClass dyadicPlace)
  at71 : s = .common85121 → ∀ z : Quad71, star z = -z → z ≠ 0 →
    place71Abscissa (place71RootMap z) * place71Abscissa (-place71RootMap z) =
      qpol (K:=LocalClosure exceptional71) g71 →
    G.brauer.represents exceptional71 (place71GraphCochain z) (G.localClass exceptional71)

def GoodRows : Prop :=
  ∀ (q : ℕ) [hq : Fact q.Prime], ¬q ∣ s.supportProduct →
      s.SplitAt (finitePlace q hq.out) ∨
      Nonempty (IntegralCups G.brauer q (G.localClass (finitePlace q hq.out)))

/-- AP evaluation on a half divisor. The correction at every place is the
localization of the same global correction. A split character admits the
zero second differential or the zero first trivializer. -/
structure DivisorRule : Prop where
  half : ∀ v (m : completion v), s.HalfUse v m →
    G.brauer.represents v (halfRepresentative s v m) (G.localClass v)
  split : ∀ v, s.SplitAt v → Nonempty (SplitCups G.brauer s v (G.localClass v))

theorem graph_rows (D : DivisorRule G) (R : ExceptionalRows G) :
    SignedGraphRepresentatives G PairSeed.checkedChartArithmetic where
  trace i hi m hm := by
    have hs : s ≠ .common85121 := by
      rintro rfl
      exact hi
    rw [← half_trace s _ m hs]
    exact D.half _ m (s.half_use _ _ hm)
  dyadic := R.dyadic
  at71 := R.at71
  commonHalf eq i _ m hm := by
    subst s
    rw [← half_common]
    exact D.half _ m (PairSeed.half_use _ _ _ hm)

theorem signed_evaluation (D : DivisorRule G) (R : ExceptionalRows G) (U : GoodRows G) :
    ∃ (C : s.Charts) (B : RelativeBrauer), Matches C B
      (p (ofSign s false I hx) (ofSign s true I hy)) :=
  (graph_rows G D R).existsMatches D.split U

end
#print axioms signed_evaluation
end Seven.Tower.Pairing
