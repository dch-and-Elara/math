import Tower.SeedCurves
import Tower.PacketCurves
import Tower.TopComparison

namespace Seven.Tower.Curves
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.Norm
open Seven.Tower.Jacobian Seven.Tower.Detection Seven.Tower.LocalGlobal
open Finset
noncomputable section

variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
    {B : SignAction.FieldInputs N} (F : Uniform.PrimeFamily B) (m : ℕ)

structure Rational where
  initial : ∀ u v, Old F.D u v
  pair : ∀ u v, (u || v) = true → (initial u v).CrossData
  more : ∀ S ⊆ range m, ∀ (hs : S.Nonempty) u v, NonemptyData F S hs u v

/-- The rational input has been removed from the quadratic steps. -/
structure Quadratic (D : Data) (m : ℕ) : Prop where
  a : ∀ s ⊆ range m, ∀ b,
    ∃ (V : Type) (_ : Fintype V)
      (S : Link D 0 V (Sh D 0 (baseTwist D s false b)) (Sh D 0 (baseTwist D s true b))
        (Sh D 1 (firstTwist D s b))),
      S.T.pts.Realizes (J D 0 (baseTwist D s false b)) (J D 0 (baseTwist D s true b))
        (J D 1 (firstTwist D s b)) ∧ S.T.First b
  b : ∀ s ⊆ range m,
    ∃ (V : Type) (_ : Fintype V)
      (S : Link D 1 V (Sh D 1 (firstTwist D s false)) (Sh D 1 (firstTwist D s true))
        (Sh D 2 (packet D s))),
      S.T.pts.Realizes (J D 1 (firstTwist D s false)) (J D 1 (firstTwist D s true))
        (J D 2 (packet D s)) ∧ S.T.Second
  pair : ∀ j < m, ∀ s ⊆ range m, (∀ i ∈ s, j < i) →
    ∃ (V : Type) (_ : Fintype V)
      (S : Link D (j+2) V (Sh D (j+2) (packet D s))
        (Sh D (j+2) (packet D s * D.radicand (j+2))) (Sh D (j+3) (packet D s))),
      S.T.pts.Realizes (J D (j+2) (packet D s))
        (J D (j+2) (packet D s * D.radicand (j+2))) (J D (j+3) (packet D s)) ∧
      S.T.Higher j

variable {F m}

theorem rational (A : Rational F m) (S : Finset ℕ) (h : S ⊆ range m) (u v : Bool) :
    Module.Finite ℤ (J F.D 0 (baseTwist F.D S u v)) ∧
    Norm.Descent (Sh F.D 0 (baseTwist F.D S u v)) S u v
      (Module.finrank ℤ (J F.D 0 (baseTwist F.D S u v))) := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · exact (A.initial u v).descent (A.pair u v)
  · exact (A.more S h hs u v).descent

theorem realize (A : Rational F m) (T : Quadratic F.D m) :
    Realized F.D (Sh F.D) (J F.D) m :=
  ⟨rational A,T.a,T.b,T.pair⟩

variable (D : Data) (m : ℕ)
lemma head1 : scalar D true false = D.twist (headChar m 1 0) :=
  (seed_eq D true false).1.trans (twists D m).1.symm
lemma head2 : scalar D false true = D.twist (headChar m 0 1) :=
  (seed_eq D false true).1.trans (twists D m).2.1.symm
lemma head3 : scalar D true true = D.twist (headChar m 1 1) :=
  (seed_eq D true true).1.trans (twists D m).2.2.symm

variable {m}
structure TopInput (A : Rational F m) where
  Q : Quartic F.D m
  a : Q.Natural F.avoid (head1 F.D m) (A.initial true false).Jmap
  b : Q.Natural F.avoid (head2 F.D m) (A.initial false true).Jmap
  c : Q.Natural F.avoid (head3 F.D m) (A.initial true true).Jmap

theorem level (A : Rational F m) (T : Quadratic F.D m)
    (P : PairData (parts F.D (m+2))) (H : TopInput A) :
    Conclusion F.D F.avoid m := by
  apply conclude
  exact at_level F.avoid (fun p hp => (F.arithmetic p hp).1) (realize A T) P H.Q.target
    (H.Q.leaf _ _ _ H.a) (H.Q.leaf _ _ _ H.b) (H.Q.leaf _ _ _ H.c)

end
#print axioms rational
#print axioms level
end Seven.Tower.Curves
