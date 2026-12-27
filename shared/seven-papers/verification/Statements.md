# Selected Lean statements

These types were printed by Lean. Follow each name to its source. The group codes match [the build inventory](../README.md). Definitions and the explicit input hypotheses are part of the statements.

## Paper 15 (01)

### [Ising.full_sequence_iff](../formal/Pins/Equivalence.lean)

```lean
∀ {V : ℕ → Type u_1} [inst : (n : ℕ) → Fintype (V n)] [inst_1 : (n : ℕ) → DecidableEq (V n)]
  (J : (n : ℕ) → Ising.Interaction (V n)),
  (∀ (n : ℕ), Ising.FiniteHolley (V n)) →
    (∀ (n : ℕ), Ising.DSS (J n)) →
      (∀ (n : ℕ), Ising.Lebowitz (J n)) →
        (Filter.Tendsto (fun n => Ising.matrixNorm (Ising.correlationMatrix (J n))) Filter.atTop
            Filter.atTop ↔
          ∃ p,
            ∃ (hp : ∀ (n : ℕ), 0 ≤ p n) (h1 : ∀ (n : ℕ), p n ≤ 1),
              ∃ f,
                Filter.Tendsto p Filter.atTop (nhds 0) ∧
                  (∀ (n : ℕ) (s : Ising.ZeroState (V n)), f n s = 1 ∨ f n s = -1) ∧
                    (∀ᶠ (n : ℕ) in Filter.atTop, 87 / 256 ≤ Ising.variance (Ising.zeroLaw (J n)) (f n)) ∧
                      Filter.Tendsto
                        (fun n =>
                          Ising.jointClue (Ising.zeroLaw (J n)) (Ising.bernoulliMask (p n) ⋯ ⋯) (f n))
                        Filter.atTop (nhds 1))
```

### [Ising.ising_delta_clue](../formal/Ising/Upper.lean)

```lean
∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] {B : Finset V} {η : Ising.Config V}
  (J : Ising.Interaction V),
  Ising.DSS J →
    Ising.MonotoneBoundaryCoupling J →
      ∀ (g : V → ℝ) (q : Ising.Law (Finset V)) (f : Ising.State B η → ℝ) {δ : ℝ},
        0 ≤ δ →
          (∀ (x : V), Ising.reveal q x ≤ δ) →
            Ising.jointClue (Ising.gibbs J g B η) q f ≤
              min 1 (δ * Ising.matrixNorm (Ising.correlationMatrix J))
```

### [Ising.critical_plus_square_clue](../formal/Ising/PlanarApplications.lean)

```lean
∀ {A a C : ℝ},
  0 ≤ A →
    0 < a →
      0 ≤ C →
        (∀ (n : ℕ), Ising.DSS (Ising.criticalSquare n)) →
          (∀ (n : ℕ), Ising.MonotoneBoundaryCoupling (Ising.criticalSquare n)) →
            (∀ (n : ℕ) (x y : Ising.SquareBox n),
                x ≠ y → Ising.corr (Ising.criticalSquare n) x y ≤ A * ↑(Ising.gridDist x y) ^ (-1 / 4)) →
              (∀ (n : ℕ),
                  16 ≤ n →
                    ∀ (x y : Ising.SquareBox n),
                      n / 16 ≤ Ising.squareMargin x →
                        n / 16 ≤ Ising.squareMargin y →
                          n / 16 ≤ Ising.gridDist x y →
                            a * ↑n ^ (-1 / 4) ≤ Ising.corr (Ising.criticalSquare n) x y) →
                (∀ (n : ℕ) (x : Ising.SquareBox n),
                    8 ≤ n →
                      n / 8 ≤ Ising.squareMargin x →
                        |Ising.spinMean (Ising.criticalSquarePlus n) x| ≤ C * ↑n ^ (-1 / 8)) →
                  (∀ (n m ℓ : ℕ) (h : ℓ + m ≤ n) (x y : Ising.SquareBox m),
                      Ising.corr (Ising.criticalSquare m) x y ≤
                        (Ising.criticalSquarePlus n).mean fun s =>
                          Ising.spin (↑s ((Ising.squareInsert m n ℓ h) x)) *
                            Ising.spin (↑s ((Ising.squareInsert m n ℓ h) y))) →
                    (∀ (n : ℕ) (x y : Ising.SquareBox n),
                        0 ≤ Ising.spinCov (Ising.criticalSquarePlus n) x y) →
                      ∃ B N,
                        0 < B ∧
                          ∀ n ≥ N,
                            ∀ (U : Finset (Ising.SquareBox n)),
                              Ising.clue (Ising.criticalSquarePlus n) Ising.totalSpin U ≤
                                min 1 (B * ↑U.card / ↑n ^ (1 / 4))
```

### [Ising.freeBroadcast_arbitrary_exhaustion_vanishing](../formal/Ising/InfiniteTree.lean)

```lean
∀ (b : ℕ),
  1 ≤ b →
    ∀ (β : ℝ) (hβ : 0 ≤ β),
      Ising.FiniteBroadcastGibbs b β hβ →
        Ising.BallTwoPoint b β hβ →
          Real.tanh β * √↑b < 1 →
            (∀ (r : ℕ), Ising.DSS (Ising.ballInteraction b r β hβ)) →
              (∀ (r : ℕ), Ising.MonotoneBoundaryCoupling (Ising.ballInteraction b r β hβ)) →
                ∀ (S : ℕ → Finset (Ising.TreeVertex b)) (q : (n : ℕ) → Ising.Law (Finset ↥(S n)))
                  (f : (n : ℕ) → Ising.ZeroState ↥(S n) → ℝ) (δ : ℕ → ℝ),
                  Filter.Tendsto δ Filter.atTop (nhds 0) →
                    (∀ (n : ℕ), 0 ≤ δ n) →
                      (∀ (n : ℕ) (x : ↥(S n)), Ising.reveal (q n) x ≤ δ n) →
                        Filter.Tendsto
                          (fun n =>
                            Ising.jointClue
                              (Ising.treeCylinder (Ising.freeBroadcastMeasure b β)
                                (Ising.treeSubsetEmbed (S n)))
                              (q n) (f n))
                          Filter.atTop (nhds 0)
```

### [Ising.freeBroadcast_endpoint_exhaustion](../formal/Ising/TreeExhaustion.lean)

```lean
∀ (b : ℕ),
  1 < b →
    ∀ (β : ℝ) (hβ : 0 ≤ β),
      ↑b * Real.tanh β ^ 2 = 1 →
        Ising.FiniteBroadcastGibbs b β hβ →
          Ising.BallTwoPoint b β hβ →
            (∀ (r : ℕ), Ising.Lebowitz (Ising.ballInteraction b r β hβ)) →
              ∀ (S : ℕ → Finset (Ising.TreeVertex b)),
                (∀ (v : Ising.TreeVertex b), ∀ᶠ (n : ℕ) in Filter.atTop, v ∈ S n) →
                  ∃ r,
                    Filter.Tendsto r Filter.atTop Filter.atTop ∧
                      Filter.Tendsto (Ising.sphereRate b β ∘ r) Filter.atTop (nhds 0) ∧
                        ∀ᶠ (n : ℕ) in Filter.atTop,
                          ∃ e,
                            e.trans (Ising.treeSubsetEmbed (S n)) = Ising.sphereAddress b (r n) ∧
                              have μ :=
                                Ising.treeCylinder (Ising.freeBroadcastMeasure b β)
                                  (Ising.treeSubsetEmbed (S n));
                              have q := Ising.promoteMask (Ising.sphereSample b β (r n)) e;
                              have f := Ising.tiePlusMajority ∘ Ising.restrictSpin e;
                              (∀ (x : ↥(S n)), Ising.reveal q x ≤ Ising.sphereRate b β (r n)) ∧
                                (∀ (s : Ising.ZeroState ↥(S n)), f s = 1 ∨ f s = -1) ∧
                                  9 / 2048 ≤ Ising.jointClue μ q f ∧ 87 / 256 ≤ Ising.variance μ f
```

### [Ising.freeBroadcast_leaf_majority_reconstruction](../formal/Ising/TreeMajority.lean)

```lean
∀ (b : ℕ),
  1 < b →
    ∀ (β : ℝ) (hβ : 0 ≤ β),
      ↑b * Real.tanh β ^ 2 = 1 →
        Ising.FiniteBroadcastGibbs b β hβ →
          Ising.BallTwoPoint b β hβ →
            (∀ (r : ℕ), Ising.Lebowitz (Ising.ballInteraction b r β hβ)) →
              ∀ (r : ℕ),
                have μ :=
                  Ising.treeCylinder (Ising.freeBroadcastMeasure b β)
                    ((Ising.sphereEmbedding b r).trans (Ising.treeBallEmbedding b (r + 1)));
                9 / 2048 ≤ Ising.jointClue μ (Ising.sphereSample b β r) Ising.tiePlusMajority ∧
                  87 / 256 ≤ Ising.variance μ Ising.tiePlusMajority
```

## Paper 16 (02)

### [Width.graph_conclusions](../formal/Rate/Corollary.lean)

```lean
∀ {A : Type} [inst : Fintype A] [Nonempty A],
  ThetaGauge.TarskiSeidenberg →
    ∀ (G : SimpleGraph A),
      Width.LovaszDuality G → Width.ConjugateAbove (Width.graphTheta G) → Width.WidthConclusion G
```

### [Width.odd_cycle_conclusions](../formal/Rate/Corollary.lean)

```lean
ThetaGauge.TarskiSeidenberg →
  ∀ (m : ℕ),
    7 ≤ m →
      Odd m →
        Width.LovaszDuality (SimpleGraph.cycleGraph m) →
          Width.graphTheta (SimpleGraph.cycleGraph m) =
              ↑m * Real.cos (Real.pi / ↑m) / (1 + Real.cos (Real.pi / ↑m)) →
            Width.WidthConclusion (SimpleGraph.cycleGraph m)
```

### [Width.mean_log_width_diverges](../formal/Width/Mean.lean)

```lean
∀ {A : Type u_1} {H : Type u_2} [inst : Fintype A] [inst_1 : Fintype H],
  ThetaGauge.TarskiSeidenberg →
    ∀ {r : A → A → Prop} {τ : ℝ} (Rep : Width.AlphabetRepresentation r τ),
      (∀ (a : A), r a a) →
        0 < τ →
          Width.ConjugateAbove τ →
            ∀ (S : ℕ → Type u_3) [inst_2 : (j : ℕ) → Fintype (S j)] (E : (j : ℕ) → Width.Edges A (S j))
              (n : ℕ → ℕ) (s t : (j : ℕ) → S j),
              (∀ (j : ℕ), Width.Code r (E j) (n j) (s j) (t j)) →
                Filter.Tendsto n Filter.atTop Filter.atTop →
                  Filter.Tendsto
                      (fun j =>
                        ↑(Fintype.card (Width.AcceptedWord (E j) (n j) (s j) (t j))) ^ (↑(n j))⁻¹)
                      Filter.atTop (nhds τ) →
                    Filter.Tendsto
                      (fun j =>
                        Width.meanLogWidth (n j) fun i =>
                          Fintype.card (Width.CutState (E j) (n j) (s j) (t j) i))
                      Filter.atTop Filter.atTop
```

### [Width.narrow_cut_density_zero](../formal/Width/Result.lean)

```lean
∀ {A : Type u_1} {H : Type u_2} [inst : Fintype A] [inst_1 : Fintype H],
  ThetaGauge.TarskiSeidenberg →
    ∀ {r : A → A → Prop} {τ : ℝ} (Rep : Width.AlphabetRepresentation r τ),
      (∀ (a : A), r a a) →
        0 < τ →
          Width.ConjugateAbove τ →
            ∀ (W : ℕ),
              1 ≤ W →
                ∀ (S : ℕ → Type uS) [inst_2 : (j : ℕ) → Fintype (S j)]
                  (E : (j : ℕ) → Width.Edges A (S j)) (n : ℕ → ℕ) (s t : (j : ℕ) → S j),
                  (∀ (j : ℕ), Width.Code r (E j) (n j) (s j) (t j)) →
                    Filter.Tendsto n Filter.atTop Filter.atTop →
                      Filter.Tendsto
                          (fun j =>
                            ↑(Fintype.card (Width.AcceptedWord (E j) (n j) (s j) (t j))) ^ (↑(n j))⁻¹)
                          Filter.atTop (nhds τ) →
                        Filter.Tendsto
                          (fun j => ↑(Width.narrowCuts (E j) (n j) (s j) (t j) W).card / (↑(n j) + 1))
                          Filter.atTop (nhds 0)
```

### [Persistence.stationary_attainment](../formal/Persistence/Attain.lean)

```lean
∀ {L I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [Countable L] [inst_3 : TopologicalSpace L]
  [DiscreteTopology L] [inst_5 : MeasurableSpace L] [BorelSpace L] (G : Width.ConeGauge I)
  (B : L → Matrix I I ℝ),
  (∀ (l : L) (i j : I), 0 ≤ B l i j) →
    (∀ (l : L) (u : I → ℝ), (∀ (i : I), 0 ≤ u i) → G.V ((B l).mulVec u) ≤ G.V u) →
      ∀ (tests : Finset (MvPolynomial I ℝ)),
        (∀ u ∈ G.unit,
            ∀ (y : I → ℝ),
              (∀ p ∈ tests,
                  ((MvPolynomial.eval y) p = 0 ↔ (MvPolynomial.eval u) p = 0) ∧
                    (0 < (MvPolynomial.eval y) p ↔ 0 < (MvPolynomial.eval u) p)) →
                y ∈ G.unit) →
          ∀ (μ : MeasureTheory.ProbabilityMeasure (Persistence.Path L ↑G.unit)),
            (∀ (t : ℤ), MeasureTheory.MeasurePreserving (Width.shiftPath t) ↑μ ↑μ) →
              (∀ᵐ (p : Persistence.Path L ↑G.unit) ∂↑μ,
                  ∀ (t : ℤ), (B (p t).1).mulVec ↑(p t).2 = ↑(p (t + 1)).2) →
                ∃ n word u, 0 < n ∧ u ≠ 0 ∧ (Width.matrixWord (B ∘ word) n).mulVec u = u
```

### [Width.semialgebraic_finite_attainment_jsr](../formal/Width/JSR.lean)

```lean
∀ {L I : Type} [inst : Fintype L] [inst_1 : Nonempty L] [inst_2 : Fintype I] [inst_3 : DecidableEq I]
  [Nonempty I] (A : L → Matrix I I ℝ),
  (∀ (l : L) (i j : I), 0 ≤ A l i j) →
    ∀ (G : Width.ConeGauge I),
      0 < Width.jointSpectralRadius A →
        (∀ (l : L) (x : I → ℝ),
            (∀ (i : I), 0 ≤ x i) → G.V ((A l).mulVec x) ≤ Width.jointSpectralRadius A * G.V x) →
          ThetaGauge.IsSemialgebraic G.unit →
            ∃ n a,
              0 < n ∧
                Width.realSpectralRadius (Width.matrixWord (A ∘ a) n) = Width.jointSpectralRadius A ^ n
```

### [Width.nondet_width_density_gap](../formal/Width/Nondeterministic.lean)

```lean
∀ {A : Type u_3} {H : Type u_4} [inst : Fintype A] [inst_1 : Fintype H],
  ThetaGauge.TarskiSeidenberg →
    ∀ {r : A → A → Prop} {τ δ : ℝ} (Rep : Width.AlphabetRepresentation r τ),
      (∀ (a : A), r a a) →
        0 < τ →
          Width.ConjugateAbove τ →
            0 < δ →
              ∀ (W : ℕ),
                ∃ C R,
                  0 < C ∧
                    0 < R ∧
                      R < τ ∧
                        ∀ (S : Type u_5) [inst_2 : Fintype S] (E : Width.Edges A S) (n : ℕ) (s t : S),
                          Width.IndependentLanguage r (Width.acceptedLanguage E n s t) →
                            δ * (↑n + 1) ≤ ↑(Width.narrowCuts E n s t W).card →
                              ↑(Fintype.card (Width.AcceptedWord E n s t)) ≤ C * R ^ n
```

### [Width.rectangle_rank_cut_density_zero](../formal/Width/RankDensity.lean)

```lean
∀ {A : Type u_1} [inst : Fintype A] {H : Type u_2} [inst_1 : Fintype H],
  ThetaGauge.TarskiSeidenberg →
    ∀ {r : A → A → Prop} {τ : ℝ} (Rep : Width.AlphabetRepresentation r τ),
      (∀ (a : A), r a a) →
        0 < τ →
          Width.ConjugateAbove τ →
            ∀ (n : ℕ → ℕ) (L : ℕ → Set (List A)),
              (∀ (j : ℕ), Width.IndependentLanguage r (L j)) →
                ∀ (π : (j : ℕ) → Equiv.Perm (Fin (n j))) (R : ℕ),
                  Filter.Tendsto n Filter.atTop Filter.atTop →
                    Filter.Tendsto
                        (fun j => ↑(Fintype.card (Width.LanguageWord (n j) (L j))) ^ (↑(n j))⁻¹)
                        Filter.atTop (nhds τ) →
                      Filter.Tendsto
                        (fun j =>
                          ↑{i ∈ Finset.range (n j + 1) |
                                  Width.HasRectangleCover (Width.orderedLanguage (n j) (L j) (π j)) (n j)
                                    i R}.card /
                            (↑(n j) + 1))
                        Filter.atTop (nhds 0)
```

### [Width.unfolding_rank_density_gap](../formal/Width/RankGap.lean)

```lean
∀ {A : Type u_1} {H : Type u_2} [inst : Fintype A] [inst_1 : Fintype H],
  ThetaGauge.TarskiSeidenberg →
    ∀ {r : A → A → Prop} {τ δ : ℝ} (Rep : Width.AlphabetRepresentation r τ),
      (∀ (a : A), r a a) →
        0 < τ →
          Width.ConjugateAbove τ →
            0 < δ →
              ∀ (R₀ : ℕ),
                ∃ C R,
                  0 < C ∧
                    0 < R ∧
                      R < τ ∧
                        ∀ (K : Type u_3) [inst_2 : Field K] (n : ℕ) (L : Set (List A))
                          (π : Equiv.Perm (Fin n)),
                          Width.IndependentLanguage r L →
                            δ * (↑n + 1) ≤
                                ↑{i ∈ Finset.range (n + 1) |
                                      (Width.indicatorUnfolding K (Width.orderedLanguage n L π) n
                                            i).rank ≤
                                        R₀}.card →
                              ↑(Fintype.card (Width.LanguageWord n L)) ≤ C * R ^ n
```

### [Width.GuardGrowth.seven_width_four](../formal/GuardGrowth/Seven.lean)

```lean
∀ {S : Type u} [inst : Fintype S],
  Width.GuardGrowth.WeightedPerfectTheorem →
    Width.GuardGrowth.StrongPerfectTheorem →
      ∀ (s : S),
        Fintype.card S ≤ 4 → ∀ (n : ℕ), Width.GuardGrowth.codeMax Width.GuardGrowth.seven s n = 3 ^ n
```

### [Width.GuardGrowth.seven_no_finiteness](../formal/GuardGrowth/Seven.lean)

```lean
∀ {S : Type u} [inst : Fintype S] (s : S),
  Width.GuardGrowth.PerronFrobenius (Width.GuardGrowth.GuardNode Width.GuardGrowth.seven s × S) →
    Width.GuardGrowth.upperRate (Width.GuardGrowth.codeMax Width.GuardGrowth.seven s) =
        Width.OddCycle.tau 7 →
      ∀ (f : ℕ → Width.GuardGrowth.GuardLetter Width.GuardGrowth.seven s) {n : ℕ},
        0 < n →
          Width.GuardGrowth.radius (Width.matrixWord (fun i => (f i).lifted) n) ^ (↑n)⁻¹ ≠
            Width.GuardGrowth.upperRate (Width.GuardGrowth.codeMax Width.GuardGrowth.seven s)
```

### [Width.GuardGrowth.bounded_width_jsr](../formal/GuardGrowth/Main.lean)

```lean
∀ {A : Type u_1} {S : Type u_2} [inst : Fintype A] [inst_1 : Fintype S] (r : A → A → Prop) (s : S)
  (a : A),
  (∀ (b : A), r b b) →
    have R := Width.GuardGrowth.upperRate (Width.GuardGrowth.codeMax r s);
    Filter.Tendsto (Width.GuardGrowth.nthRoot (Width.GuardGrowth.codeMax r s)) Filter.atTop (nhds R) ∧
      Filter.Tendsto (Width.GuardGrowth.nthRoot (Width.GuardGrowth.productMax r s a)) Filter.atTop
          (nhds R) ∧
        IsLUB (Width.GuardGrowth.nthRoot (Width.GuardGrowth.codeMax r s) '' Set.Ici 1) R ∧
          IsGLB (Width.GuardGrowth.nthRoot (Width.GuardGrowth.productMax r s a) '' Set.Ici 1) R
```

### [Width.GuardGrowth.sup_width_eq_capacity](../formal/GuardGrowth/Capacity.lean)

```lean
∀ {A : Type u_1} [inst : Fintype A] {r : A → A → Prop} (a : A),
  (∀ (a : A), r a a) →
    sSup (Set.range (Width.GuardGrowth.widthRate r)) = sSup (Width.GuardGrowth.ordinaryRates r)
```

### [Width.GuardGrowth.Det.approximation](../formal/GuardGrowth/DetRates.lean)

```lean
∀ {A : Type u_1} {S : Type u_2} [inst : Fintype A] [inst_1 : Fintype S] {r : A → A → Prop} (s : S)
  (a : A),
  (∀ (a : A), r a a) →
    ∀ {ε : ℝ},
      0 < ε →
        ∀ᶠ (n : ℕ) in Filter.atTop,
          Width.GuardGrowth.Det.lower r s a n ≤
              Width.GuardGrowth.upperRate (Width.GuardGrowth.Det.maxCode r s) ∧
            Width.GuardGrowth.upperRate (Width.GuardGrowth.Det.maxCode r s) ≤
                Width.GuardGrowth.nthRoot (Width.GuardGrowth.Det.maxProduct r s a) n ∧
              Real.log (Width.GuardGrowth.nthRoot (Width.GuardGrowth.Det.maxProduct r s a) n) -
                  Real.log (Width.GuardGrowth.Det.lower r s a n) <
                ε
```

### [Width.GuardGrowth.Det.sup_det_eq_capacity](../formal/GuardGrowth/DetRates.lean)

```lean
∀ {A : Type u_1} [inst : Fintype A] {r : A → A → Prop} (a : A),
  (∀ (a : A), r a a) →
    sSup (Set.range (Width.GuardGrowth.Det.detRate r)) = sSup (Width.GuardGrowth.ordinaryRates r)
```

## Paper 13 v2 (03)

### [Journal.Forests.commonForestCover](../formal/ForestBase/Design/Main.lean)

```lean
∀ {k t : ℕ} (hk : 2 ≤ k), 3 * k * (k - 1) / 2 < t → Journal.Forests.RelabelResult hk t
```

### [Journal.Forests.Small.proposition8](../formal/Common/Main.lean)

```lean
Journal.Forests.Small.Proposition8
```

### [Seven.Elongation.theorem7](../formal/Elongation/Represented.lean)

```lean
∀ {k t a b : ℕ},
  2 ≤ k →
    0 < t →
      1 ≤ a →
        1 ≤ b →
          ∃ r s,
            have P :=
              Seven.Elongation.familyOf fun z => (Journal.Forests.Representation.graphicSum k t z, r z);
            have Q :=
              Seven.Elongation.familyOf fun z => (Journal.Forests.Representation.matchingSum k t z, s z);
            have U := fun u => P u ∧ Q u;
            have q := ↑(3 * k * t) / ↑(min (3 * k * t) (3 * t + min a b));
            Seven.Elongation.simple P ∧
              Seven.Elongation.simple Q ∧
                Seven.Elongation.cost U q ∧
                  (∀ (c : ℝ), Seven.Elongation.cost U c → q ≤ c) ∧
                    (Seven.Elongation.partitioned U k ↔ t ≤ k * a + k * b / 2) ∧
                      (k * a + k * b / 2 < t →
                        Seven.Elongation.Opt (Seven.Elongation.partitioned U) (k + 1) ∧
                          Seven.Elongation.Opt (Seven.Elongation.partitioned P) k ∧
                            Seven.Elongation.Opt (Seven.Elongation.partitioned Q) k)
```

### [Journal.Forests.Small.Count.orderedG](../formal/Common/PartitionNumbers.lean)

```lean
Nat.card (Journal.Forests.Small.Count.partitions Journal.Forests.Small.G) = 720
```

### [Journal.Forests.Small.Count.orderedH](../formal/Common/PartitionNumbers.lean)

```lean
Nat.card (Journal.Forests.Small.Count.partitions Journal.Forests.Small.H) = 576
```

## Paper 17 (04)

### [Affine.monotone_affine_rigidity](../formal/Affine/Rigidity.lean)

```lean
∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] (A : Matrix ι ι Affine.Bit)
  (b : Affine.Cube ι),
  A.det ≠ 0 →
    ∀ (f : Affine.Cube ι → ℝ),
      Affine.IsIncreasing f →
        Affine.IsIncreasing (f ∘ Affine.affine A b) → ∃ e, f ∘ Affine.affine A b = f ∘ ⇑(Affine.coord e)
```

### [Affine.binary_moment_threshold](../formal/Affine/Moments.lean)

```lean
∀ {p : ℝ},
  0 < p →
    ((∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) Affine.Bit) (b : Affine.Cube (Fin n))
        (f : Affine.Cube (Fin n) → ℝ),
        L.det ≠ 0 →
          Affine.IsIncreasing f → Affine.moment p f ≤ Affine.moment p (f ∘ Affine.affine L b)) ↔
      p ≤ 1)
```

### [Affine.FiniteAlphabet.nonlocal_boolean_lex_counterexample](../formal/Affine/LexBoundary.lean)

```lean
∀ {R : Type u_3} [inst : CommRing R] [inst_1 : Fintype R] [Nontrivial R],
  ¬IsLocalRing R →
    ∃ ord,
      ∃ (_ : Affine.FiniteAlphabet.CommonLexProductOrder ord),
        ∃ L f,
          IsUnit L.det ∧
            Affine.FiniteAlphabet.BoolValued f ∧
              Affine.OrderedCoordinates (fun x => ord) f ∧
                have g := f ∘ Affine.FiniteAlphabet.affineMap L 0;
                Affine.FiniteAlphabet.BoolValued g ∧
                  Affine.OrderedCoordinates (fun x => ord) g ∧
                    ¬Affine.FiniteAlphabet.CoordinateSymbolEquivalent f g ∧
                      Affine.FiniteAlphabet.degreeMoment 1 f = Affine.FiniteAlphabet.degreeMoment 1 g ∧
                        (∀ (ρ : ℝ),
                            0 < ρ →
                              ρ < 1 →
                                Affine.FiniteAlphabet.resamplingNoise ρ f <
                                  Affine.FiniteAlphabet.resamplingNoise ρ g) ∧
                          ∀ (α : ℝ),
                            0 < α →
                              α < 1 →
                                Affine.FiniteAlphabet.degreeMoment α g <
                                  Affine.FiniteAlphabet.degreeMoment α f
```

### [Affine.FiniteAlphabet.additive_comparison_iff](../formal/Affine/AdditiveBoundary.lean)

```lean
∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : Fintype G] [Nontrivial G],
  Affine.FiniteAlphabet.AdditiveComparison G ↔ Affine.FiniteAlphabet.CyclicPrimePower G
```

### [Affine.FiniteAlphabet.nonlocal_real_lex_counterexample](../formal/Affine/RealLexBoundary.lean)

```lean
∀ {R : Type u_3} [inst : CommRing R] [inst_1 : Fintype R] [Nontrivial R],
  ¬IsLocalRing R →
    ∃ ord,
      ∃ (_ : Affine.FiniteAlphabet.CommonLexProductOrder ord),
        ∃ L f,
          IsUnit L.det ∧
            (∀ (x : Fin 2 → R), 0 ≤ f x) ∧
              Affine.OrderedCoordinates (fun x => ord) f ∧
                have g := f ∘ Affine.FiniteAlphabet.affineMap L 0;
                ¬Affine.FiniteAlphabet.CoordinateSymbolEquivalent f g ∧
                  Affine.FiniteAlphabet.degreeMoment 1 g < Affine.FiniteAlphabet.degreeMoment 1 f ∧
                    (∀ (ρ : ℝ),
                        0 < ρ →
                          ρ < 1 →
                            Affine.FiniteAlphabet.resamplingNoise ρ f <
                              Affine.FiniteAlphabet.resamplingNoise ρ g) ∧
                      ∀ (α : ℝ),
                        0 < α →
                          Affine.FiniteAlphabet.degreeMoment α g < Affine.FiniteAlphabet.degreeMoment α f
```

### [Affine.FiniteAlphabet.nonlocal_real_lex_sharp](../formal/Affine/RealLexBoundary.lean)

```lean
∀ {R : Type u_3} [inst : CommRing R] [inst_1 : Fintype R] [Nontrivial R],
  ¬IsLocalRing R →
    ∃ ord,
      ∃ (_ : Affine.FiniteAlphabet.CommonLexProductOrder ord),
        ∃ L f,
          (Affine.FiniteAlphabet.BooleanFirstMoment fun x => ord) ∧
            ¬Affine.FiniteAlphabet.BoolValued f ∧
              IsUnit L.det ∧
                (∀ (x : Fin 2 → R), 0 ≤ f x) ∧
                  Affine.OrderedCoordinates (fun x => ord) f ∧
                    have g := f ∘ Affine.FiniteAlphabet.affineMap L 0;
                    ¬Affine.FiniteAlphabet.CoordinateSymbolEquivalent f g ∧
                      Affine.FiniteAlphabet.degreeMoment 1 g < Affine.FiniteAlphabet.degreeMoment 1 f ∧
                        (∀ (ρ : ℝ),
                            0 < ρ →
                              ρ < 1 →
                                Affine.FiniteAlphabet.resamplingNoise ρ f <
                                  Affine.FiniteAlphabet.resamplingNoise ρ g) ∧
                          ∀ (α : ℝ),
                            0 < α →
                              Affine.FiniteAlphabet.degreeMoment α g <
                                Affine.FiniteAlphabet.degreeMoment α f
```

### [Affine.FiniteAlphabet.boolean_lex_firstMoment](../formal/Affine/LexTheorem.lean)

```lean
∀ {T : Type u} [inst : Fintype T] [inst_1 : LinearOrder T] {R : T → Type v}
  [inst_2 : (t : T) → CommRing (R t)] {I : Type u_1} [inst_3 : Fintype I] [inst_4 : DecidableEq I]
  [inst_5 : (t : T) → Fintype (R t)] [∀ (t : T), IsLocalRing (R t)] (O : I → (t : T) → LinearOrder (R t))
  (L : Matrix I I ((t : T) → R t)) (b : I → (t : T) → R t),
  IsUnit L.det →
    ∀ (f : (I → (t : T) → R t) → ℝ),
      Affine.FiniteAlphabet.BoolValued f →
        Affine.OrderedCoordinates (fun i => Affine.FiniteAlphabet.factorLex (O i)) f →
          Affine.FiniteAlphabet.degreeMoment 1 f ≤
            Affine.FiniteAlphabet.degreeMoment 1 (f ∘ Affine.FiniteAlphabet.affineMap L b)
```

### [Affine.FiniteAlphabet.finite_ring_crt_firstMoment](../formal/Affine/LexCRT.lean)

```lean
∀ (A : Type u) [inst : CommRing A] [inst_1 : Fintype A] (I : Type u_1) [inst_2 : Fintype I]
  [inst_3 : DecidableEq I],
  ∃ T x R x_1 x_2,
    ∃ (_ : ∀ (t : T), IsLocalRing (R t)),
      ∃ e,
        ∀ (x_4 : LinearOrder T) (O : I → (t : T) → LinearOrder (R t)),
          Affine.FiniteAlphabet.BooleanFirstMoment fun i => LinearOrder.lift' ⇑e ⋯
```

### [Affine.FiniteAlphabet.theorem4](../formal/Affine/FullTheorem.lean)

```lean
∀ {I : Type u_1} {K : Type u_2} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype K]
  [inst_3 : Field K] (L : Matrix I I K) (b : I → K),
  IsUnit L.det →
    ∀ (O : I → LinearOrder K),
      (Nat.Prime (Fintype.card K) ∨ ∀ (i : I), Affine.FiniteAlphabet.TranslationAperiodic K (O i)) →
        ∀ (f : (I → K) → ℝ),
          Affine.OrderedCoordinates O f →
            have g := f ∘ Affine.FiniteAlphabet.affineMap L b;
            Affine.FiniteAlphabet.firstLevel g ≤ Affine.FiniteAlphabet.firstLevel f ∧
              (Affine.FiniteAlphabet.firstLevel g = Affine.FiniteAlphabet.firstLevel f ↔
                  Affine.FiniteAlphabet.CoordinateSymbolEquivalent f g) ∧
                ∀ (P : I → LinearOrder K),
                  Affine.OrderedCoordinates P g →
                    ∃ e,
                      g =
                        f ∘
                          ⇑(Affine.FiniteAlphabet.symbols fun i =>
                                Affine.FiniteAlphabet.rankIdentification (O i) (P (e i))) ∘
                            ⇑(Affine.FiniteAlphabet.permuteCoordinates e)
```

### [Affine.FiniteAlphabet.prime_monotone_affine_common_order](../formal/Affine/FullCanonical.lean)

```lean
∀ {I : Type u_1} [inst : Fintype I] [inst_1 : DecidableEq I] {p : ℕ} [inst_2 : Fact (Nat.Prime p)]
  (L : Matrix I I (ZMod p)) (b : I → ZMod p),
  IsUnit L.det →
    ∀ (O : LinearOrder (ZMod p)) (f : (I → ZMod p) → ℝ),
      Affine.OrderedCoordinates (fun x => O) f →
        Affine.OrderedCoordinates (fun x => O) (f ∘ Affine.FiniteAlphabet.affineMap L b) →
          ∃ e,
            f ∘ Affine.FiniteAlphabet.affineMap L b = f ∘ ⇑(Affine.FiniteAlphabet.permuteCoordinates e)
```

### [Affine.FiniteAlphabet.nonlocal_boolean_nested_lex_counterexample](../formal/Affine/FullLex.lean)

```lean
∀ (R : Type u) [inst : CommRing R] [inst_1 : Fintype R] [Nontrivial R],
  ¬IsLocalRing R →
    ∃ T x,
      ∃ (_ : Nontrivial T),
        ∃ C x_2 x_3,
          ∃ (_ : ∀ (t : T), IsLocalRing (C t)),
            ∃ e,
              ∀ (x_5 : LinearOrder T) (P : (t : T) → LinearOrder (C t)),
                have ord := LinearOrder.lift' ⇑e ⋯;
                ∃ L f,
                  IsUnit L.det ∧
                    Affine.FiniteAlphabet.BoolValued f ∧
                      Affine.OrderedCoordinates (fun x => ord) f ∧
                        have g := f ∘ Affine.FiniteAlphabet.affineMap L 0;
                        Affine.FiniteAlphabet.BoolValued g ∧
                          Affine.OrderedCoordinates (fun x => ord) g ∧
                            ¬Affine.FiniteAlphabet.CoordinateSymbolEquivalent f g ∧
                              Affine.FiniteAlphabet.degreeMoment 1 f =
                                  Affine.FiniteAlphabet.degreeMoment 1 g ∧
                                (∀ (ρ : ℝ),
                                    0 < ρ →
                                      ρ < 1 →
                                        Affine.FiniteAlphabet.resamplingNoise ρ f <
                                          Affine.FiniteAlphabet.resamplingNoise ρ g) ∧
                                  ∀ (α : ℝ),
                                    0 < α →
                                      α < 1 →
                                        Affine.FiniteAlphabet.degreeMoment α g <
                                          Affine.FiniteAlphabet.degreeMoment α f
```

### [Affine.FiniteAlphabet.nonlocal_strict_noise_iff_nontrivial](../formal/Affine/FullScope.lean)

```lean
∀ {R : Type u_1} [inst : CommRing R] [inst_1 : Fintype R],
  ¬IsLocalRing R →
    (Nontrivial R ↔
      ∃ L f,
        IsUnit L.det ∧
          Affine.FiniteAlphabet.BoolValued f ∧
            Affine.FiniteAlphabet.resamplingNoise (1 / 2) f <
              Affine.FiniteAlphabet.resamplingNoise (1 / 2) (f ∘ Affine.FiniteAlphabet.affineMap L 0))
```

### [Affine.FiniteAlphabet.High.D97](../formal/Affine/BandResults.lean)

```lean
∀ (K : Type u_2) [inst : Field K] [inst_1 : Fintype K],
  ∃ O f A,
    Affine.FiniteAlphabet.BoolValued f ∧
      Affine.OrderedCoordinates (fun x => O) f ∧
        IsUnit A.det ∧
          Affine.FiniteAlphabet.High.fourierMoment 5 (f ∘ Affine.FiniteAlphabet.affineMap A 0) <
            Affine.FiniteAlphabet.High.fourierMoment 5 f
```

### [Affine.Band.D98](../formal/Affine/BandResults.lean)

```lean
∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] {k : ℕ},
  Affine.Band.large k 1 < Fintype.card ι →
    IsLeast (Affine.Band.achievable (Affine.Band.ends k)) (2 * k + 1)
```

### [Affine.Band.D99](../formal/Affine/BandResults.lean)

```lean
∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] {k : ℕ},
  max (4 * k) (k * 2 ^ k) < Fintype.card ι →
    IsLeast (Affine.Band.achievable fun f => Affine.Band.Boolean f ∧ Affine.Band.ends k f) (k + 1)
```

### [Affine.Band.D100](../formal/Affine/BandResults.lean)

```lean
∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] {k : ℕ}
  {P : Submodule Affine.Bit (Affine.Cube ι)},
  Affine.Band.Distance P (max (4 * k) (Affine.Band.budget (Module.finrank Affine.Bit ↥P) k)) →
    k ≤ Fintype.card ι →
      IsLeast (Affine.Band.achievable fun f => Affine.Band.Boolean f ∧ Affine.Band.Near P k f)
        (k + Module.finrank Affine.Bit ↥P)
```

### [Affine.Band.D100_all](../formal/Affine/BandResults.lean)

```lean
∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] {k : ℕ}
  {P : Submodule Affine.Bit (Affine.Cube ι)},
  Affine.Band.Distance P (max (4 * k) (Affine.Band.budget (Module.finrank Affine.Bit ↥P) k)) →
    IsLeast (Affine.Band.achievable fun f => Affine.Band.Boolean f ∧ Affine.Band.Near P k f)
      (min k (Fintype.card ι) + Module.finrank Affine.Bit ↥P)
```

### [Affine.Band.D101](../formal/Affine/BandResults.lean)

```lean
∀ {ι : Type u_1} {κ : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : Fintype κ]
  [DecidableEq κ] {k : ℕ} {B : ι → κ},
  Function.Surjective B →
    Affine.Band.large k (Fintype.card κ) < Fintype.card ι →
      IsLeast (Affine.Band.achievable (Affine.Band.InBands (Affine.Band.blocks B) k))
        (2 * k + Fintype.card κ)
```

## Paper 18 (05)

### [Network.dimension_one_region](../formal/Patches/Dimension.lean)

```lean
∀ {s n : ℕ} (G : Network.Topology s n) {K : Set ℝ},
  K.Nonempty → IsCompact K → Network.assouadDim K = 1 → Network.ExactRegion G K = Network.LinearRegion G
```

### [Network.assouad_subcritical_region](../formal/Network/Subcritical.lean)

```lean
∀ {s n : ℕ} (G : Network.Topology s n) {K : Set ℝ},
  IsCompact K →
    0 < Network.assouadDim K →
      Network.assouadDim K < 1 →
        Network.ExactRegion G K =
          Network.scaleSource G (Network.assouadDim K) ⁻¹' Network.DiscreteRegion G
```

### [Network.window_quantize_integral](../formal/Network/WindowQuantization.lean)

```lean
∀ {K : Set ℝ} (T : Network.SeparatedPartitions K) {s n : ℕ} (G : Network.Topology s n) {d : Fin s → ℕ}
  {b : Fin n → ℕ} (f : Network.Analog G d b) {L : Fin n → NNReal},
  Network.Gains G L f →
    ∀ {M : ℝ},
      1 ≤ M →
        (∀ (v : Fin n), 2 * ↑(L v) ≤ M) →
          ∀ (a m : ℕ) (base : Network.Source d),
            Network.Supported K base →
              ∃ F,
                ∀ (ν : MeasureTheory.Measure (Network.Source d)),
                  (∀ᵐ (x : Network.Source d) ∂ν, Network.SameContext T a base x) →
                    ∫⁻ (x : Network.Source d), Network.normalizedLabelError T G F x ∂ν ≤
                      ENNReal.ofReal ((4 / Network.atomGap T (a + m)) ^ 2) *
                        ∫⁻ (x : Network.Source d), Network.normalizedSquareError G f x ∂ν
```

### [Network.fanoPower_binary_least](../formal/Network/FanoRates.lean)

```lean
∀ (q : ℕ), IsLeast (Network.IndexBinaryRegion (Network.fanoIndex q)) (3 ^ q)
```

### [Network.fanoPower_vanishing_least](../formal/Network/FanoRates.lean)

```lean
∀ (q : ℕ), IsLeast (closure (Network.GraphVanishingLimits (Network.fanoPower q))) (3 ^ q)
```

### [Network.fanoPower_linear_width_lower](../formal/Network/LexLinear.lean)

```lean
∀ (q : ℕ) {d b : ℕ} (f : Network.GraphLinearIndexCode (Network.fanoPower q) d b),
  Network.GraphLinearExact f → (58 / 19) ^ q * ↑d ≤ ↑b
```

### [Network.decoder_only_interval_exact_region](../formal/Network/IntervalDigits.lean)

```lean
∀ {s : ℕ} (S : Network.SideInfo s), Network.IndexDecoderRegion S = Network.IndexBinaryRegion S
```

### [Network.sliding_robust_achievability](../formal/Network/SlidingUpper.lean)

```lean
∀ {s n : ℕ} (G : Network.Topology s n) {K : Set ℝ} (T : Network.SeparatedPartitions K)
  {μ : MeasureTheory.Measure ℝ} [inst : MeasureTheory.IsProbabilityMeasure μ],
  IsCompact K →
    ∀ (hμ : μ Kᶜ = 0),
      0 < Network.slidingDimension T μ hμ →
        Network.scaleSource G (Network.slidingDimension T μ hμ) ⁻¹' Network.DiscreteVanishingRegion G ⊆
          Network.RobustRegion G μ
```

### [Network.sliding_zero_positive_budgets](../formal/Network/SlidingUpper.lean)

```lean
∀ {s n : ℕ} (G : Network.Topology s n) {K : Set ℝ} (T : Network.SeparatedPartitions K)
  {μ : MeasureTheory.Measure ℝ} [inst : MeasureTheory.IsProbabilityMeasure μ],
  IsCompact K →
    ∀ (hμ : μ Kᶜ = 0),
      Network.slidingDimension T μ hμ = 0 →
        ∀ {d : Fin s → ℕ} {b : Fin n → ℕ} (f : Network.Discrete G d b 2 2),
          Network.ZeroError G f →
            ∀ {N ε : ℝ},
              0 < N →
                0 < ε →
                  ((Network.normalized G d b N).1, fun w => ε * (Network.normalized G d b N).2 w) ∈
                    Network.RobustRegion G μ
```

### [Network.finite_window_to_binary](../formal/Network/WindowLower.lean)

```lean
∀ {s n l m : ℕ} {K : Set ℝ} (T : Network.SeparatedPartitions K) (G : Network.Topology s n)
  {D A : Fin s → ℕ} {b c : Fin n → ℕ} {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ],
  MeasurableSet K →
    μ Kᶜ = 0 →
      ∀ (F : Network.Analog G D b) {L : Fin n → NNReal},
        Network.Gains G L F →
          ∀ {M : ℝ},
            1 ≤ M →
              (∀ (v : Fin n), 2 * ↑(L v) ≤ M) →
                (∀ (i : Fin s), Network.bookFits T μ l m (D i) (A i)) →
                  (∀ (v : Fin n),
                      G.demand v = none → (2 * Network.windowBudget T (M ^ n) m + 1) ^ b v ≤ 2 ^ c v) →
                    ∀ {τ : ℝ},
                      0 < τ →
                        (∀ (i : Fin s), A i ≠ 0 → 0 < D i ∧ τ * ↑(∑ j, D j) ≤ ↑(D i)) →
                          ∃ g,
                            ENNReal.ofReal (Network.binaryBlockError G g) ≤
                              Network.windowErrorConstant T s l m τ * Network.normalizedMSE G μ F
```

### [Network.outer_failure_bound](../formal/Network/OuterDiagram.lean)

```lean
∀ {s n l m Q : ℕ} {K : Set ℝ} (T : Network.SeparatedPartitions K) (G : Network.Topology s n)
  {D A : Fin s → ℕ} {b c : Fin n → ℕ} [NeZero Q] (F : Network.LabelDiagram G D b (T.size (l + m)) Q)
  (E : (i : Fin s) → Network.Digits 2 (A i) → Network.Block (D i)),
  (∀ (i : Fin s), Network.OuterBook T l m (E i)) →
    (∀ (v : Fin n), G.demand v = none → Q ^ b v ≤ 2 ^ c v) →
      ∀ {τ : ℝ},
        0 < τ →
          (∀ (i : Fin s), A i ≠ 0 → 0 < D i ∧ τ * ↑(∑ j, D j) ≤ ↑(D i)) →
            ∃ g,
              ∀ (x : Network.BinarySources A),
                ¬Network.BinarySuccess G g x →
                  ENNReal.ofReal τ ≤
                    ENNReal.ofReal (2 * (↑(T.size (l + m)) + 1)) *
                      Network.normalizedLabelError T G F fun i => E i (x i)
```

### [Network.sliding_robust_converse](../formal/Network/SlidingLower.lean)

```lean
∀ {s n : ℕ} (G : Network.Topology s n) {K : Set ℝ} (T : Network.SeparatedPartitions K)
  {μ : MeasureTheory.Measure ℝ} [inst : MeasureTheory.IsProbabilityMeasure μ],
  MeasurableSet K →
    ∀ (hμ : μ Kᶜ = 0),
      0 < Network.slidingDimension T μ hμ →
        Network.RobustRegion G μ ⊆
          Network.scaleSource G (Network.slidingDimension T μ hμ) ⁻¹' Network.DiscreteVanishingRegion G
```

### [Network.sliding_robust_region](../formal/Network/SlidingLower.lean)

```lean
∀ {s n : ℕ} (G : Network.Topology s n) {K : Set ℝ} (T : Network.SeparatedPartitions K)
  {μ : MeasureTheory.Measure ℝ} [inst : MeasureTheory.IsProbabilityMeasure μ],
  IsCompact K →
    ∀ (hμ : μ Kᶜ = 0),
      0 < Network.slidingDimension T μ hμ →
        Network.RobustRegion G μ =
          Network.scaleSource G (Network.slidingDimension T μ hμ) ⁻¹' Network.DiscreteVanishingRegion G
```

### [Network.Align.robust_rows](../formal/Network/AlignAssembly.lean)

```lean
∀ {V : Type} {S : Network.SideGraph V} {α : V → ℝ} {β : ℝ} [inst : Fintype V],
  Network.Align.Inputs →
    ∀ (r : Network.Align.Sequence S α β), ∃ r' A, Nonempty (Network.Align.Rows A.dim S α β)
```

### [Network.Align.closed_constraint](../formal/Network/AlignMain.lean)

```lean
∀ {V : Type} [inst : Fintype V],
  Network.Align.Inputs →
    ∀ (S : Network.SideGraph V) (C : Set ((V → ℝ) × ℝ)),
      IsClosed C →
        (∀ (u : (V → ℝ) × ℝ) (X Y : Network.Align.Widths) (s : ℕ → ℝ)
            (A : Network.Align.Affiliated X Y s) (a : Network.Align.Rows A.dim S u.1 u.2), u ∈ C) →
          closure {u | Nonempty (Network.Align.Sequence S u.1 u.2)} ⊆ C
```

### [Network.Align.fano_separation](../formal/Network/AlignMain.lean)

```lean
Network.Align.Inputs →
  ∀ (q : ℕ),
    Fintype.card (Network.FanoWords q) = 7 ^ q ∧
      IsLeast (Network.IndexBinaryRegion (Network.fanoIndex q)) (3 ^ q) ∧
        IsLeast (closure (Network.GraphVanishingLimits (Network.fanoPower q))) (3 ^ q) ∧
          (∀ {d b : ℕ} (f : Network.GraphLinearIndexCode (Network.fanoPower q) d b),
              Network.GraphLinearExact f → (58 / 19) ^ q * ↑d ≤ ↑b) ∧
            (∀ b ∈ closure (Network.Align.UniformLimits (Network.fanoPower q)), (58 / 19) ^ q ≤ b) ∧
              (0 < q → 3 ^ q < (58 / 19) ^ q)
```

### [Network.Source.gaussian_dag_scale_point](../formal/Network/SourceDAGAlignment.lean)

```lean
∀ {s n : ℕ} (G : Network.Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ},
  Network.Align.Chaos →
    ∀ {f : Network.Analog G d b} {L : Fin n → NNReal},
      Network.Gains G L f →
        ∀ (start m : ℕ),
          0 < m →
            ∀ {loss : Network.Align.Vec (Network.Source.SourceCoord d) → ℝ},
              MeasureTheory.Integrable loss (Network.Align.γ (Network.Source.SourceCoord d)) →
                ∃ k ∈ Finset.range m,
                  ∃ x,
                    ∑ v,
                          Network.Align.remAvg (Network.Source.gaussianPorts G f v)
                            (Network.Align.step (start + k + 1)) x +
                        loss x ≤
                      (2 *
                            ∑ v,
                              Network.Align.size (Network.Source.PortCoord G v) *
                                Network.Source.portGain G L v ^ 2) /
                          ↑m +
                        Network.Align.avg loss
```

### [Network.Source.gaussian_dag_cut](../formal/Network/SourceDAGAlignment.lean)

```lean
∀ {s n : ℕ} (G : Network.Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ},
  Network.Align.Chaos →
    Network.Align.NormalMGF →
      Network.Align.SVD →
        ∀ {f : Network.Analog G d b} {L : Fin n → NNReal},
          Network.Gains G L f →
            ∀ (v : Fin n) {t τ W N : ℝ},
              0 < t →
                t ≤ 1 →
                  0 < τ →
                    τ ≤ 1 / 2 →
                      Network.Align.size (Network.Source.SourceCoord d) ≤ W * N →
                        Network.Align.size (Network.Source.PortCoord G v) ≤ W * N →
                          Network.Align.size (Fin (Network.outputDim G d b v)) ≤ W * N →
                            ∀ (x : Network.Align.Vec (Network.Source.SourceCoord d)),
                              have a := -Real.log τ;
                              have lam := √(τ * (1 + a));
                              have J := Network.Align.first (Network.Source.gaussianPorts G f v) t x;
                              have A :=
                                Network.Align.first
                                  (fun z =>
                                    Network.run G f (Network.Source.unflatten (Network.Align.φ ∘ z)) v)
                                  t x;
                              ∃ T P,
                                Network.Align.Orth P ∧
                                  Network.Align.Bound T τ⁻¹ ∧
                                    Network.Align.Bound (J ∘ₗ P) τ ∧
                                      T ∘ₗ J = LinearMap.id - P ∧
                                        Network.Source.nuclearDual (A ∘ₗ P) ≤
                                          W * N *
                                              (√τ * ((1 + ↑(L v) ^ 2) / 2) +
                                                lam *
                                                  ((↑(L v) * Network.Source.portGain G L v) ^ 2 +
                                                      ↑(L v) ^ 2 +
                                                    4)) +
                                            2 * a / (τ * lam) *
                                              Network.Align.remAvg (Network.Source.gaussianPorts G f v) t
                                                x
```

### [Network.Source.equal_dimension_separation](../formal/Network/SourceSeparation.lean)

```lean
Network.Align.Inputs →
  ∀ (q : ℕ) {a : ℝ},
    0 < a →
      a < 1 →
        have S := Network.fanoIndex q;
        let G := Network.Source.indexDAG S;
        have dimensions := fun μ =>
          MeasureTheory.IsProbabilityMeasure μ ∧
            MeasureTheory.NullSingletonClass μ ∧
              μ.MutuallySingular MeasureTheory.volume ∧
                IsCompact μ.support ∧
                  dimH μ.support = ENNReal.ofReal a ∧
                    Network.assouadDim μ.support = 1 ∧ Network.HasInformationDimension μ a;
        ∃ μ₁ μ₂,
          dimensions μ₁ ∧
            dimensions μ₂ ∧
              IsLeast (Network.Source.symmetricCosts S (Network.RobustRegion G μ₁)) (a * 3 ^ q) ∧
                (∀ c ∈ Network.Source.symmetricCosts S (Network.RobustRegion G μ₂), a * 3 ^ q < c) ∧
                  7 ^ q ∈ Network.Source.symmetricCosts S (Network.RobustRegion G μ₂) ∧
                    ∀ μ ∈ {μ₁, μ₂},
                      ∀ c ∈ Network.Source.symmetricCosts S (Network.ExactRegion G μ.support),
                        (58 / 19) ^ q ≤ c
```

### [Network.Source.fano_mixture_gap_users](../formal/Network/SourceDiscussion.lean)

```lean
∀ (q : ℕ) {α : ℝ},
  0 < α →
    α < 1 →
      have S := Network.fanoIndex q;
      let G := Network.Source.indexDAG S;
      ∃ p c,
        0 < p ∧
          p < 1 ∧
            0 < c ∧
              c ∈
                  Network.Source.symmetricCosts S
                    (Network.RobustRegion G (Network.Source.mixedLaw α p 2 3)) ∧
                ∀
                  b ∈
                    Network.Source.symmetricCosts S
                      (Network.ExactRegion G (Network.Source.mixedLaw α p 2 3).support),
                  ↑(7 ^ q) ^ Real.logb 7 (58 / 57) / 2 ≤ b / c
```

### [Network.VectorSource.euclidean_region](../formal/Network/SourceVectorNorm.lean)

```lean
∀ {m s n : ℕ} (G : Network.Topology s n) (K : Set (Network.Block m)),
  closure (Network.VectorSource.EuclideanExactLimits G K) = Network.VectorSource.ExactRegion G K
```

### [Network.VectorSource.euclidean_ud_region](../formal/Network/SourceVectorNorm.lean)

```lean
∀ {m s n : ℕ} (G : Network.Topology s n) {K : Set (Network.Block m)},
  IsCompact K →
    0 < Network.VectorSource.euclideanAssouadDim K →
      Network.VectorSource.EuclideanUniformlyDisconnected K →
        closure (Network.VectorSource.EuclideanExactLimits G K) =
          Network.scaleSource G (Network.VectorSource.euclideanAssouadDim K) ⁻¹' Network.DiscreteRegion G
```

### [Network.VectorSource.euclidean_full_region](../formal/Network/SourceVectorNorm.lean)

```lean
∀ {m s n : ℕ} (G : Network.Topology s n) {K : Set (Network.Block m)},
  0 < m →
    Network.VectorSource.euclideanAssouadDim K = ↑m →
      closure (Network.VectorSource.EuclideanExactLimits G K) =
        Network.scaleSource G ↑m ⁻¹' Network.LinearRegion G
```

### [Network.format_RMS_rate](../formal/Network/FormatTheoremOne.lean)

```lean
∀ {s : ℕ} (S : Network.SideInfo s),
  0 < s →
    ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ],
      μ (Set.Icc 0 1)ᶜ = 0 →
        Network.FormatIndexRMSRegion S μ =
          Set.Ici (Network.formatUpperInfoDimension μ * Network.formatBinaryInf S)
```

### [Network.format_pure_compact_interval_RMS_region](../formal/Network/FormatPureRMSAffine.lean)

```lean
∀ {s n : ℕ} {G : Network.Topology s n} (P : Network.FormatPureSources G) (ν : MeasureTheory.Measure ℝ)
  [MeasureTheory.IsProbabilityMeasure ν] (l : ℝ) (w : NNReal),
  0 < w →
    ν (Set.Icc l (l + ↑w))ᶜ = 0 →
      0 < Network.formatIntervalUpperInfoDimension ν l ↑w →
        Network.FormatPureRMSRegion P ν =
          Network.scaleSource G (Network.formatIntervalUpperInfoDimension ν l ↑w) ⁻¹'
            Network.DiscreteVanishingRegion G
```

### [Network.format_pure_zero_routed_region](../formal/Network/FormatPureRMSZero.lean)

```lean
∀ {s n : ℕ} {G : Network.Topology s n} {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ],
  μ (Set.Icc 0 1)ᶜ = 0 →
    ∀ (P : Network.FormatPureSources G),
      Network.formatUpperInfoDimension μ = 0 →
        ∀ {c : Fin n → ℕ} (f : Network.Discrete G (fun x => 1) c 2 2),
          Network.ZeroError G f →
            Network.FormatPureRMSRegion P μ =
              {z | (∀ (i : Fin s), 0 ≤ z.1 i) ∧ ∀ (w : Network.Wire G), 0 ≤ z.2 w}
```

### [Network.format_strata_closed_rates](../formal/Network/FormatLawStatistics.lean)

```lean
∀ {m : ℕ} {D : Network.FormatDefinability} {T : Network.FormatLawChartTheory m D} {s : ℕ}
  (S : Network.SideInfo s) (H : Network.FormatLawRateGeometry D T)
  (μ : MeasureTheory.Measure (Network.Block m)) [MeasureTheory.IsProbabilityMeasure μ],
  ∃ L rTop,
    IsGreatest {r | μ (Network.formatLawStratum L r) ≠ 0} rTop ∧
      Network.FormatLawClosedRates D S μ false =
          Set.Ici
            ((∑ r ∈ Finset.range (m + 1), ↑r * μ.real (Network.formatLawStratum L r)) *
              Network.formatLinearRate S) ∧
        Network.FormatLawClosedRates D S μ true = Set.Ici (↑rTop * Network.formatLinearRate S)
```

### [Network.format_strata_actual_closures](../formal/Network/FormatLawStatistics.lean)

```lean
∀ {m : ℕ} {D : Network.FormatDefinability} {T : Network.FormatLawChartTheory m D} {s : ℕ}
  (S : Network.SideInfo s) (H : Network.FormatLawRateGeometry D T),
  (∀ {X Y : Type} {g : X → Y} {U : Set Y}, D.Map g → D.Rel U → D.Rel (g ⁻¹' U)) →
    ∀ (μ : MeasureTheory.Measure (Network.Block m)) [MeasureTheory.IsProbabilityMeasure μ],
      ∃ L rTop,
        IsGreatest {r | μ (Network.formatLawStratum L r) ≠ 0} rTop ∧
          closure (Network.FormatLawLimits D S μ false) =
              Set.Ici
                ((∑ r ∈ Finset.range (m + 1), ↑r * μ.real (Network.formatLawStratum L r)) *
                  Network.formatLinearRate S) ∧
            closure (Network.FormatLawLimits D S μ true) = Set.Ici (↑rTop * Network.formatLinearRate S)
```

### [Network.format_law_scalar_mean](../formal/Network/FormatLawStatistics.lean)

```lean
∀ {D : Network.FormatDefinability} {T : Network.FormatLawChartTheory 1 D}
  {μ : MeasureTheory.Measure (Network.Block 1)} [MeasureTheory.IsProbabilityMeasure μ]
  (L : Network.FormatLayeredAtlas D T μ),
  (∀ (A : Set (Network.Block 1)), T.Below 0 A → A.Finite) →
    (∀ (x : Network.Block 1), T.Below 0 {x}) → Network.formatAtlasMean L.atlas μ = μ.real {x | μ {x} = 0}
```

### [Network.format_law_strong_converse](../formal/Network/FormatLawRates.lean)

```lean
∀ {s m : ℕ} {S : Network.SideInfo s} {D : Network.FormatDefinability}
  {T : Network.FormatLawChartTheory m D} {μ : MeasureTheory.Measure (Network.Block m)}
  [MeasureTheory.IsProbabilityMeasure μ] (H : Network.FormatLawRateGeometry D T)
  (L : Network.FormatLayeredAtlas D T μ) {n b : ℕ → ℕ}
  (f : (k : ℕ) → Network.IndexCode S (n k) (b k) (Network.Block m) ℝ),
  (∀ (k : ℕ), Network.FormatLawCode D (f k)) →
    Filter.Tendsto n Filter.atTop Filter.atTop →
      ∀ {ρ : ℝ},
        0 ≤ ρ →
          ρ < Network.formatAtlasMean L.atlas μ * Network.formatLinearRate S →
            (∀ᶠ (k : ℕ) in Filter.atTop, ↑(b k) / ↑(n k) ≤ ρ) →
              Filter.Tendsto
                (fun k => (Network.formatLawBlock s (n k) μ).real (Network.formatLawWin (f k)))
                Filter.atTop (nhds 0)
```

### [Network.format_scalar_exact_success_kl](../formal/Network/Bernoulli.lean)

```lean
∀ {u d b : ℕ} {S : Network.SideInfo u} (μ : MeasureTheory.Measure ℝ)
  [MeasureTheory.IsProbabilityMeasure μ] (f : Network.IndexCode S d b ℝ ℝ),
  Network.FormatScalarMaskLinear (Network.formatScalarAtlas μ) μ f →
    ∀ {r rate : ℝ},
      0 < r →
        r < μ.real (Network.formatScalarAtoms μ)ᶜ →
          μ.real (Network.formatScalarAtoms μ)ᶜ < 1 →
            ↑b < rate * ↑⌊r * ↑d⌋₊ →
              (∀ (g : Network.GraphLinearIndexCode S ⌊r * ↑d⌋₊ b),
                  Network.GraphLinearExact g → rate * ↑⌊r * ↑d⌋₊ ≤ ↑b) →
                (Network.formatScalarIID μ u d).real (Network.formatScalarWin f) ≤
                  ↑u *
                    Real.exp (-↑d * Network.formatBernoulliKL r (μ.real (Network.formatScalarAtoms μ)ᶜ))
```

### [Network.format_scalar_exact_success_zero](../formal/Network/Bernoulli.lean)

```lean
∀ {u d b : ℕ} {S : Network.SideInfo u} (μ : MeasureTheory.Measure ℝ)
  [MeasureTheory.IsProbabilityMeasure μ] (f : Network.IndexCode S d b ℝ ℝ),
  Network.FormatScalarMaskLinear (Network.formatScalarAtlas μ) μ f →
    ∀ {rate : ℝ},
      μ.real (Network.formatScalarAtoms μ)ᶜ = 1 →
        ↑b < rate * ↑d →
          (∀ (g : Network.GraphLinearIndexCode S d b), Network.GraphLinearExact g → rate * ↑d ≤ ↑b) →
            (Network.formatScalarIID μ u d) (Network.formatScalarWin f) = 0
```

### [Network.Language.countable_linear](../formal/Network/LanguagePieces.lean)

```lean
∀ {s n : ℕ} (G : Network.Topology s n) (L : Network.SourceLayout G) {d : Fin s → ℕ} {b : Fin n → ℕ}
  (enc : (i : Fin s) → Network.Block (d i) → Network.WireBlock G L d b i)
  {S : Network.Language.Signature} {D : Network.FormatDefinability}
  (C : Network.Language.Cells D G L d b) (f : ℕ → Network.Analog G d b) (g : Network.Analog G d b),
  (∀ (v : Fin n),
      L.origin v = none →
        ∀
          (p :
            Network.Inputs G (fun i => Network.Block (d i))
              (fun v => Network.Block (Network.outputDim G d b v)) v),
          ∃ k, g v p = f k v p) →
    ∀ (μ : (i : Fin s) → MeasureTheory.Measure (Network.Block (d i)))
      [∀ (i : Fin s), MeasureTheory.IsProbabilityMeasure (μ i)],
      (∀ (i : Fin s), Measurable (enc i)) →
        Network.Language.Interprets S D →
          (∀ (k : ℕ), Network.Language.Program S L fun x => f k) →
            Network.Language.Consistent C →
              (∀ (i : Fin s) (A : Set (Fin (d i) → ℝ)),
                  (C.dim i).productDef id A → (C.dim i).productDim id A < ↑(d i) → (μ i) A = 0) →
                (MeasureTheory.Measure.pi μ) (Network.Language.Wins G L enc g) ≠ 0 →
                  ∃ l, Network.Exact G Set.univ fun v => ⇑(l v)
```

### [Network.Language.selected_trace](../formal/Network/LanguageExecution.lean)

```lean
∀ {s : ℕ} {d : Fin s → ℕ} {ι : Type} [Countable ι] (tr : ι → Network.Language.ExecutionTrace d)
  (μ : (i : Fin s) → MeasureTheory.Measure (Network.Block (d i)))
  [∀ (i : Fin s), MeasureTheory.IsProbabilityMeasure (μ i)] (exec : Network.Source d → Option ι)
  (Win : Set (Network.Source d)),
  (∀ᵐ (x : Network.Source d) ∂MeasureTheory.Measure.pi μ, x ∈ Win → ∃ t, exec x = some t) →
    (∀ x ∈ Win,
        ∀ (t : ι), exec x = some t → x ∈ Network.FormatTameTrace.exactSet (tr t).topology (tr t).ports) →
      (∀ (t : ι) (i : Fin s) (A : Set (Network.Block (d i))),
          (tr t).ports.projection.rawSmall i A → (μ i) A = 0) →
        (MeasureTheory.Measure.pi μ) Win ≠ 0 →
          ∃ t, (MeasureTheory.Measure.pi μ) {x | x ∈ Win ∧ exec x = some t} ≠ 0 ∧ (tr t).linear
```

### [Network.Language.budget_impossibility](../formal/Network/LanguageExecution.lean)

```lean
∀ {s : ℕ} {d : Fin s → ℕ} {ι : Type} [Countable ι] (tr : ι → Network.Language.ExecutionTrace d)
  (μ : (i : Fin s) → MeasureTheory.Measure (Network.Block (d i)))
  [∀ (i : Fin s), MeasureTheory.IsProbabilityMeasure (μ i)] (exec : Network.Source d → Option ι)
  (Win : Set (Network.Source d)),
  (∀ᵐ (x : Network.Source d) ∂MeasureTheory.Measure.pi μ, x ∈ Win → ∃ t, exec x = some t) →
    (∀ x ∈ Win,
        ∀ (t : ι), exec x = some t → x ∈ Network.FormatTameTrace.exactSet (tr t).topology (tr t).ports) →
      (∀ (t : ι) (i : Fin s) (A : Set (Network.Block (d i))),
          (tr t).ports.projection.rawSmall i A → (μ i) A = 0) →
        (∀ (t : ι), ¬(tr t).linear) → (MeasureTheory.Measure.pi μ) Win = 0
```

### [Network.Language.program_uniform_grid](../formal/Network/LanguageTheorems.lean)

```lean
∀ {s n m : ℕ} {G : Network.Topology s n} {L : Network.SourceLayout G} {d : Fin s → ℕ} {b : Fin n → ℕ}
  {D : Network.FormatDefinability} {S : Network.Language.Signature},
  Network.Language.Interprets S D →
    ∀ (C : Network.Language.Cells D G L d b),
      Network.Language.Density D (Network.Language.Space G L d b) →
        ∀ (f : Network.Block m → Network.Analog G d b),
          Network.Language.Program S L f →
            Network.Language.Infeasible G d b →
              ∀ (ε : ℝ),
                0 < ε →
                  ∃ B,
                    ∀ (A : Finset ℝ),
                      B ≤ A.card →
                        ∀ (θ : Network.Block m)
                          (enc : (i : Fin s) → Network.Block (d i) → Network.WireBlock G L d b i),
                          (MeasureTheory.Measure.pi (Network.formatGridLaw G L A enc)).real
                              (Network.formatRelation G L (f θ)) <
                            ε
```

### [Network.Language.program_polynomial_grid](../formal/Network/LanguageTheorems.lean)

```lean
∀ {s n m : ℕ} {G : Network.Topology s n} {L : Network.SourceLayout G} {d : Fin s → ℕ} {b : Fin n → ℕ}
  {D : Network.FormatDefinability},
  Network.Language.Interprets Network.Language.orderedField D →
    ∀ (C : Network.Language.Cells D G L d b),
      Network.Language.Regularity D (Network.Language.Space G L d b) →
        Network.Language.Elimination D G L d b →
          ∀ (f : Network.Block m → Network.Analog G d b),
            Network.Language.Program Network.Language.orderedField L f →
              Network.Language.Infeasible G d b →
                ∃ H γ,
                  0 < H ∧
                    0 < γ ∧
                      ∀ (A : Finset ℝ),
                        A.Nonempty →
                          ∀ (θ : Network.Block m)
                            (enc : (i : Fin s) → Network.Block (d i) → Network.WireBlock G L d b i),
                            (MeasureTheory.Measure.pi (Network.formatGridLaw G L A enc)).real
                                (Network.formatRelation G L (f θ)) ≤
                              H * ↑A.card ^ (-γ)
```

### [Network.Language.program_error_floor_ae](../formal/Network/ClippedFloor.lean)

```lean
∀ {s n m : ℕ} {G : Network.Topology s n} {L : Network.SourceLayout G} {d : Fin s → ℕ} {b : Fin n → ℕ}
  {D : Network.FormatDefinability} {X : Type} [inst : MetricSpace X] [CompactSpace X]
  [inst_2 : MeasurableSpace X] [BorelSpace X] {A : Type} {S : Network.Language.Signature},
  Network.Language.Interprets S D →
    ∀ (C : Network.Language.Cells D G L d b),
      Network.Language.Consistent C →
        ∀ (U : Network.Language.Boxes D G d b),
          (∀ (v : Fin n), L.origin v = none → ∃ lo hi, U.A v = Set.Icc lo hi) →
            ∀ (embed : X → Network.Language.Tuples G L d b),
              Continuous embed →
                ∀ (ρ : (i : Fin s) → MeasureTheory.ProbabilityMeasure (Network.Block (d i))),
                  (∀ (i : Fin s) (E : Set (Fin (d i) → ℝ)),
                      (C.dim i).productDef id E → (C.dim i).productDim id E < ↑(d i) → ↑(ρ i) Eᶜ ≠ 0) →
                    ∀ (μ : A → MeasureTheory.ProbabilityMeasure X),
                      (∀ (a : A), Network.Language.Independent embed ρ (μ a)) →
                        ∀ (f : Network.Block m → Network.Analog G d b),
                          Network.Language.Program S L f →
                            ∀ (θ : A → Network.Block m),
                              (∀ (a : A), Network.Language.Good U L (f (θ a))) →
                                (∀ (a : A),
                                    ∀ᵐ (x : X) ∂↑(μ a),
                                      ∀ (v : Fin n),
                                        L.origin v = none →
                                          Network.Language.atPort G L (f (θ a)) (embed x) v ∈ U.A v) →
                                  Network.Language.Infeasible G d b →
                                    ∃ ε,
                                      0 < ε ∧
                                        ∀ (a : A),
                                          ε ≤
                                            ∫ (x : X),
                                              Network.formatGraphLoss G L (f (θ a)) (embed x) ∂↑(μ a)
```

### [Network.Language.program_ae](../formal/Network/LanguageTheorems.lean)

```lean
∀ {s n : ℕ} {G : Network.Topology s n} {L : Network.SourceLayout G} {d : Fin s → ℕ} {b : Fin n → ℕ}
  {D : Network.FormatDefinability} {S : Network.Language.Signature},
  Network.Language.Interprets S D →
    ∀ (C : Network.Language.Cells D G L d b),
      Network.Language.Consistent C →
        ∀ (f : Network.Analog G d b),
          (Network.Language.Program S L fun x => f) →
            ∀ (μ : (i : Fin s) → MeasureTheory.Measure (Network.Block (d i)))
              [∀ (i : Fin s), MeasureTheory.IsProbabilityMeasure (μ i)]
              (enc : (i : Fin s) → Network.Block (d i) → Network.WireBlock G L d b i),
              (∀ (i : Fin s), Measurable (enc i)) →
                (∀ (i : Fin s) (E : Set (Fin (d i) → ℝ)),
                    (C.dim i).productDef id E → (C.dim i).productDim id E < ↑(d i) → (μ i) Eᶜ ≠ 0) →
                  (∀ᵐ (x : (i : Fin s) → Network.Block (d i)) ∂MeasureTheory.Measure.pi μ,
                      ∀ (v : Fin n) (i : Fin s) (h : G.demand v = some i),
                        Network.run G (Network.formatSeparate G L f enc) x v = Network.wanted G h x) →
                    ∃ g, Network.Exact G Set.univ fun v => ⇑(g v)
```

### [Network.format_acyclic_saturation_locallyLipschitz](../formal/Network/Saturation.lean)

```lean
∀ {s d b : ℕ} {S : Network.SideInfo s} (f : Network.IndexCode S d b ℝ ℝ) (A : Finset (Fin s))
  (rank : Fin s → ℕ),
  (∀ i ∈ A, ∀ (j : ↥(S i)), ↑j ∈ A → rank ↑j < rank i) →
    Measurable f.send →
      ∀ (E : Set (Network.SaturationRaw s d)),
        MeasurableSet E →
          MeasureTheory.volume E ≠ 0 →
            (∀ x ∈ E, ∀ (i : Fin s), f.decode i (Network.saturationInput f i x) = x i) →
              (∀ (i : Fin s), LocallyLipschitz (f.decode i)) →
                A.card * d ≤ b ∧ (b = A.card * d → ∃ g, Network.GraphLinearExact g)
```

### [Network.format_fano_uniform_local_exact_strict](../formal/Network/Saturation.lean)

```lean
∀ (q d b : ℕ),
  0 < q →
    0 < d →
      ∀ (f : Network.IndexCode (Network.fanoIndex q) d b ℝ ℝ),
        Measurable f.send →
          (∀ (i : Fin (7 ^ q)), LocallyLipschitz (f.decode i)) →
            (Network.iidSource Network.formatUnitUniform fun x => d)
                  {x | ∀ (i : Fin (7 ^ q)), f.decode i (Network.saturationInput f i x) = x i} ≠
                0 →
              3 ^ q * d < b
```

### [Network.curve_arbitrary_gap](../formal/Network/CurveComparison.lean)

```lean
∀ (P : Network.CurveSemialgebraic) (A : Network.CurveRestrictedAnalytic) (mode : Network.CurveCriterion)
  (m : ℕ),
  ∃ a,
    (∀ (i : Fin m), 0 < a i) ∧
      Network.CurveInformationDimension (Network.curveLaw a) 1 ∧
        Network.CurveRateRegion (fun x => ∅) mode a P.geom = Set.Ici (↑m + 1) ∧
          Network.CurveRateRegion (fun x => ∅) mode a A.geom = Set.Ici 1
```

### [Network.format_pure_zero_interval_region](../formal/Network/ZeroInfoBoundary.lean)

```lean
∀ {s n : ℕ} {G : Network.Topology s n} {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] (P : Network.FormatPureSources G) (l : ℝ) (w : NNReal),
  μ (Set.Icc l (l + ↑w))ᶜ = 0 →
    Network.formatIntervalUpperInfoDimension μ l ↑w = 0 →
      Network.FormatPureRMSRegion P μ =
        {z |
          z ∈ Network.nonnegativeRates G ∧
            ∀ (i : Fin s), 0 < z.1 i → Network.Routable G i ∨ ∃ a, μ = MeasureTheory.Measure.dirac a}
```

### [Network.format_pure_zero_corrected_scaling](../formal/Network/ZeroInfoBoundary.lean)

```lean
∀ {s n : ℕ} {G : Network.Topology s n} {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] (P : Network.FormatPureSources G) (l : ℝ) (w : NNReal),
  μ (Set.Icc l (l + ↑w))ᶜ = 0 →
    Network.formatIntervalUpperInfoDimension μ l ↑w = 0 →
      Network.FormatPureRMSRegion P μ =
        Network.scaleSource G 0 ⁻¹' Network.DiscreteVanishingRegion G ∩
          {z |
            z ∈ Network.nonnegativeRates G ∧
              ∀ (i : Fin s), 0 < z.1 i → Network.Routable G i ∨ ∃ a, μ = MeasureTheory.Measure.dirac a}
```

### [Network.ZeroInfoExample.uncorrected_formula_fails](../formal/Network/ZeroInfoExample.lean)

```lean
Network.ZeroInfoExample.testRate ∈
    Network.scaleSource Network.ZeroInfoExample.disconnected
        (Network.formatUpperInfoDimension Network.ZeroInfoExample.fair) ⁻¹'
      Network.DiscreteVanishingRegion Network.ZeroInfoExample.disconnected ∧
  Network.ZeroInfoExample.testRate ∉
      Network.FormatPureRMSRegion Network.ZeroInfoExample.pure Network.ZeroInfoExample.fair ∧
    Network.ZeroInfoExample.testRate ∈
      Network.FormatPureRMSRegion Network.ZeroInfoExample.pure (MeasureTheory.Measure.dirac 0)
```

### [Network.ZeroInfoExample.block_error_floor](../formal/Network/ZeroInfoExample.lean)

```lean
∀ {d : Fin 1 → ℕ} {b : Fin 2 → ℕ},
  0 < d 0 →
    ∀ (f : Network.Analog Network.ZeroInfoExample.disconnected d b),
      (∀ (v : Fin 2), Measurable (f v)) →
        1 / 4 ≤ Network.normalizedMSE Network.ZeroInfoExample.disconnected Network.ZeroInfoExample.fair f
```

### [Network.program_curve_grid_polynomial](../formal/Network/CurveGridUniform.lean)

```lean
∀ {s n m r : ℕ} {G : Network.Topology s n} {L : Network.SourceLayout G} {k : Fin s → ℕ} {b : Fin n → ℕ}
  {D : Network.FormatDefinability},
  Network.Language.Interprets Network.Language.orderedField D →
    ∀ (C : Network.Language.Cells D G L (Network.curveGridWidth k m) b),
      Network.Language.Regularity D (Network.Language.Space G L (Network.curveGridWidth k m) b) →
        Network.Language.Elimination D G L (Network.curveGridWidth k m) b →
          ∀ (f : Network.Block r → Network.Analog G (Network.curveGridWidth k m) b),
            Network.Language.Program Network.Language.orderedField L f →
              Network.Language.Infeasible G (Network.curveGridWidth k m) b →
                ∃ H γ,
                  0 < H ∧
                    0 < γ ∧
                      ∀ (a : Fin m → ℝ),
                        LinearIndependent ℚ a →
                          ∀ {N : ℕ},
                            0 < N →
                              ∀ (grid : (i : Fin s) → Network.CurveParameterGrid (k i) N)
                                (hg : ∀ (i : Fin s) (j : Fin (k i)), Function.Injective (grid i j))
                                (θ : Network.Block r) (enc : Network.CurveGridEncoder G L k m b),
                                (Network.curveGridLabelLaw k N).real
                                    {y |
                                      have x := fun i => (Network.curveGridBlock a (grid i) ⋯) (y i);
                                      ∀ (v : Fin n) (i : Fin s) (h : G.demand v = some i),
                                        Network.run G (Network.formatSeparate G L (f θ) enc) x v =
                                          Network.wanted G h x} ≤
                                  H * ↑N ^ (-γ)
```

### [Network.format_central_index_ae](../formal/Network/FormatCentralAE.lean)

```lean
∀ {s b d : ℕ} {S : Network.SideInfo s} {D : Network.FormatDefinability}
  {T : Network.FormatFiberTheory fun x => Network.Block d},
  Network.FormatCentralAEGeometry D (fun x => d) T →
    ∀ (μ : Fin s → MeasureTheory.Measure (Network.Block d))
      [∀ (i : Fin s), MeasureTheory.IsProbabilityMeasure (μ i)],
      (∀ (i : Fin s) (A : Set (Network.Block d)), T.localDef i A → T.localDim i A < ↑d → (μ i) Aᶜ ≠ 0) →
        ∀ (f : Network.IndexCode S d b ℝ ℝ),
          (∀ (i : Fin s), D.Map (f.decode i)) →
            (∀ᵐ (x : Fin s → Fin d → ℝ) ∂MeasureTheory.Measure.pi μ,
                ∀ (i : Fin s), f.decode i (f.send x, fun j => x ↑j) = x i) →
              ∃ g, Network.GraphLinearExact g
```

### [Network.format_scalar_law_success_kl](../formal/Network/FormatScalarBernoulli.lean)

```lean
∀ {s d b : ℕ} {S : Network.SideInfo s} {D : Network.FormatDefinability}
  {T : Network.FormatLawChartTheory 1 D} (H : Network.FormatLawRateGeometry D T),
  (∀ {X Y : Type} {g : X → Y} {U : Set Y}, D.Map g → D.Rel U → D.Rel (g ⁻¹' U)) →
    (∀ (A : Set (Network.Block 1)), T.Below 0 A → A.Finite) →
      (∀ (x : Network.Block 1), T.Below 0 {x}) →
        ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
          (f : Network.IndexCode S d b ℝ ℝ),
          (∀ (i : Fin s), Network.FormatPiecewise D (f.decode i)) →
            ∀ {r : ℝ},
              0 < r →
                r < μ.real (Network.formatScalarAtoms μ)ᶜ →
                  μ.real (Network.formatScalarAtoms μ)ᶜ < 1 →
                    ↑b < Network.formatLinearRate S * ↑⌊r * ↑d⌋₊ →
                      (Network.formatScalarIID μ s d).real (Network.formatScalarWin f) ≤
                        ↑s *
                          Real.exp
                            (-↑d * Network.formatBernoulliKL r (μ.real (Network.formatScalarAtoms μ)ᶜ))
```

### [Network.format_scalar_law_atomless_success_zero](../formal/Network/FormatScalarBernoulli.lean)

```lean
∀ {s d b : ℕ} {S : Network.SideInfo s} {D : Network.FormatDefinability}
  {T : Network.FormatLawChartTheory 1 D} (H : Network.FormatLawRateGeometry D T),
  (∀ {X Y : Type} {g : X → Y} {U : Set Y}, D.Map g → D.Rel U → D.Rel (g ⁻¹' U)) →
    (∀ (A : Set (Network.Block 1)), T.Below 0 A → A.Finite) →
      (∀ (x : Network.Block 1), T.Below 0 {x}) →
        ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
          [MeasureTheory.NullSingletonClass μ] (f : Network.IndexCode S d b ℝ ℝ),
          (∀ (i : Fin s), Network.FormatPiecewise D (f.decode i)) →
            ↑b < Network.formatLinearRate S * ↑d →
              (Network.formatScalarIID μ s d) (Network.formatScalarWin f) = 0
```

### [Network.format_scalar_law_success_zero](../formal/Network/FormatScalarBernoulli.lean)

```lean
∀ {s d b : ℕ} {S : Network.SideInfo s} {D : Network.FormatDefinability}
  {T : Network.FormatLawChartTheory 1 D} (H : Network.FormatLawRateGeometry D T),
  (∀ {X Y : Type} {g : X → Y} {U : Set Y}, D.Map g → D.Rel U → D.Rel (g ⁻¹' U)) →
    (∀ (A : Set (Network.Block 1)), T.Below 0 A → A.Finite) →
      (∀ (x : Network.Block 1), T.Below 0 {x}) →
        ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
          (f : Network.IndexCode S d b ℝ ℝ),
          (∀ (i : Fin s), Network.FormatPiecewise D (f.decode i)) →
            μ.real (Network.formatScalarAtoms μ)ᶜ = 1 →
              ↑b < Network.formatLinearRate S * ↑d →
                (Network.formatScalarIID μ s d) (Network.formatScalarWin f) = 0
```

### [Network.curve_rank_same_law](../formal/Network/CurveRankStatistics.lean)

```lean
∀ {m : ℕ} (a : Fin m → ℝ),
  LinearIndependent ℚ a →
    ∀ (P : Network.CurveSemialgebraic) (Q : Network.CurveRestrictedAnalytic)
      {T : Network.FormatLawChartTheory (m + 1) P.geom.code}
      {U : Network.FormatLawChartTheory (m + 1) Q.geom.code}
      (HP : Network.FormatLawRateGeometry P.geom.code T)
      (HQ : Network.FormatLawRateGeometry Q.geom.code U),
      ∃ A B, Network.CurveRankStatistics A (m + 1) ∧ Network.CurveRankStatistics B 1
```

### [Network.curve_rank_exp_statistics](../formal/Network/CurveRankExp.lean)

```lean
∀ {m : ℕ} {D : Network.FormatDefinability} {T : Network.FormatLawChartTheory (m + 1) D},
  Network.Language.Interprets Network.CurveRankExpSymbols D →
    (∀ (E : Set (Network.Block (m + 1))), T.Below 0 E → E.Finite) →
      (∀ {E : Set ℝ} {g : ℝ → Network.Block (m + 1)}, D.Rel E → D.Map g → T.Below 1 (g '' E)) →
        ∀ (a : Fin m → ℝ) (A : Network.FormatLayeredAtlas D T (Network.curveLaw a)),
          Network.CurveRankStatistics A 1
```

### [Network.curve_rank_exp_region](../formal/Network/CurveRankExp.lean)

```lean
∀ {s m : ℕ} (S : Network.SideInfo s) (L : Network.CurveOminimal)
  {T : Network.FormatLawChartTheory (m + 1) L.code} (H : Network.FormatLawRateGeometry L.code T),
  Network.Language.Interprets Network.CurveRankExpSymbols L.code →
    (∀ (E : Set (Network.Block (m + 1))), T.Below 0 E → E.Finite) →
      (∀ {E : Set ℝ} {g : ℝ → Network.Block (m + 1)}, L.code.Rel E → L.code.Map g → T.Below 1 (g '' E)) →
        ∀ (a : Fin m → ℝ) (mode : Network.CurveCriterion),
          Network.CurveRateRegion S mode a L = Set.Ici (Network.curveLinearInf S)
```

### [Network.application_fano_positive_program_width](../formal/Network/ApplicationFanoTame.lean)

```lean
∀ (L : Network.CurveOminimal) (T : Network.ApplicationFanoDimensions L)
  {signature : Network.Language.Signature},
  Network.Language.Interprets signature L.code →
    ∀ {q d b : ℕ} (f : Network.IndexCode (Network.fanoIndex q) d b ℝ ℝ),
      (∀ (i : Fin (7 ^ q)), Network.Language.Formula signature {z | f.decode i z.1 = z.2}) →
        (Network.iidSource Network.formatUnitUniform fun x => d)
              {x | ∀ (i : Fin (7 ^ q)), f.decode i (f.send x, fun j => x ↑j) = x i} ≠
            0 →
          (58 / 19) ^ q * ↑d ≤ ↑b
```

### [Network.application_fano_same_law_affine_separation](../formal/Network/ApplicationFano.lean)

```lean
∀ (L : Network.CurveOminimal) (T : Network.ApplicationFanoDimensions L)
  {signature : Network.Language.Signature},
  Network.Language.Interprets signature L.code →
    ∀ (q : ℕ),
      closure (Network.ApplicationFanoAffineRMSLimits (Network.fanoIndex q) Network.formatUnitUniform) =
          Set.Ici (3 ^ q) ∧
        ∀ {d b : ℕ} (f : Network.IndexCode (Network.fanoIndex q) d b ℝ ℝ),
          Network.ApplicationFanoAffineCode f →
            (Network.iidSource Network.formatUnitUniform fun x => d)
                  {x | ∀ (i : Fin (7 ^ q)), f.decode i (f.send x, fun j => x ↑j) = x i} ≠
                0 →
              (58 / 19) ^ q * ↑d ≤ ↑b
```

### [Network.application_fano_affine_separation_factor](../formal/Network/ApplicationFano.lean)

```lean
∀ {q d b : ℕ}, 0 < d → (58 / 19) ^ q * ↑d ≤ ↑b → (1 + 1 / 57) ^ q ≤ ↑b / ↑d / 3 ^ q
```

### [Network.affine_traces_atom_bound](../formal/Network/TraceAtom.lean)

```lean
∀ {s n : ℕ} (G : Network.Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ} {T : ℕ}
  (R : Fin T → Network.SourceLayout G) (f : Fin T → Network.Linear G d b)
  (bias : Fin T → Network.Values d b G)
  (enc : (t : Fin T) → (i : Fin s) → Network.Block (d i) → Network.WireBlock G (R t) d b i),
  (¬∃ g, Network.Exact G Set.univ fun v => ⇑(g v)) →
    ∀ (μ : Network.RawCoord d → MeasureTheory.Measure ℝ)
      [∀ (p : Network.RawCoord d), MeasureTheory.IsProbabilityMeasure (μ p)]
      (E : Fin T → Set (Network.Source d)),
      (∀ (t : Fin T), MeasureTheory.NullMeasurableSet (E t) (Network.traceProductLaw μ)) →
        (∀ (t : Fin T), E t ⊆ {x | Network.TraceExactAt G (R t) (f t) (bias t) (enc t) x}) →
          ∀ {η : ENNReal},
            (∀ (p : Network.RawCoord d) (x : ℝ), (μ p) {x} ≤ η) →
              (Network.traceProductLaw μ) (⋃ t, E t) ≤ ↑T * η
```

### [Network.affine_traces_atomless](../formal/Network/TraceAtom.lean)

```lean
∀ {s n : ℕ} (G : Network.Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ} {T : ℕ}
  (R : Fin T → Network.SourceLayout G) (f : Fin T → Network.Linear G d b)
  (bias : Fin T → Network.Values d b G)
  (enc : (t : Fin T) → (i : Fin s) → Network.Block (d i) → Network.WireBlock G (R t) d b i),
  (¬∃ g, Network.Exact G Set.univ fun v => ⇑(g v)) →
    ∀ (μ : Network.RawCoord d → MeasureTheory.Measure ℝ)
      [∀ (p : Network.RawCoord d), MeasureTheory.IsProbabilityMeasure (μ p)]
      [∀ (p : Network.RawCoord d), MeasureTheory.NullSingletonClass (μ p)]
      (E : Fin T → Set (Network.Source d)),
      (∀ (t : Fin T), MeasureTheory.NullMeasurableSet (E t) (Network.traceProductLaw μ)) →
        (∀ (t : Fin T), E t ⊆ {x | Network.TraceExactAt G (R t) (f t) (bias t) (enc t) x}) →
          (Network.traceProductLaw μ) (⋃ t, E t) = 0
```

### [Network.affine_traces_borel_atomless](../formal/Network/TraceAtom.lean)

```lean
∀ {s n : ℕ} (G : Network.Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ} {T : ℕ}
  (R : Fin T → Network.SourceLayout G) (f : Fin T → Network.Linear G d b)
  (bias : Fin T → Network.Values d b G)
  (enc : (t : Fin T) → (i : Fin s) → Network.Block (d i) → Network.WireBlock G (R t) d b i),
  (∀ (t : Fin T) (i : Fin s), Measurable (enc t i)) →
    (¬∃ g, Network.Exact G Set.univ fun v => ⇑(g v)) →
      ∀ (μ : Network.RawCoord d → MeasureTheory.Measure ℝ)
        [∀ (p : Network.RawCoord d), MeasureTheory.IsProbabilityMeasure (μ p)]
        [∀ (p : Network.RawCoord d), MeasureTheory.NullSingletonClass (μ p)],
        (Network.traceProductLaw μ) (⋃ t, {x | Network.TraceExactAt G (R t) (f t) (bias t) (enc t) x}) =
          0
```

### [Network.affine_traces_discrete_atom_bound](../formal/Network/TraceAtom.lean)

```lean
∀ {s n : ℕ} (G : Network.Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ} {T : ℕ}
  (R : Fin T → Network.SourceLayout G) (f : Fin T → Network.Linear G d b)
  (bias : Fin T → Network.Values d b G)
  (enc : (t : Fin T) → (i : Fin s) → Network.Block (d i) → Network.WireBlock G (R t) d b i),
  (¬∃ g, Network.Exact G Set.univ fun v => ⇑(g v)) →
    ∀ (μ : Network.RawCoord d → MeasureTheory.Measure ℝ)
      [∀ (p : Network.RawCoord d), MeasureTheory.IsProbabilityMeasure (μ p)]
      (K : Network.RawCoord d → Set ℝ),
      (∀ (p : Network.RawCoord d), (K p).Countable) →
        (∀ (p : Network.RawCoord d), (μ p) (K p)ᶜ = 0) →
          ∀ {η : ENNReal},
            (∀ (p : Network.RawCoord d) (x : ℝ), (μ p) {x} ≤ η) →
              (Network.traceProductLaw μ)
                  (⋃ t, {x | Network.TraceExactAt G (R t) (f t) (bias t) (enc t) x}) ≤
                ↑T * η
```

## Paper 19 (06)

### [Quantum.near_rates_of_DSW](../formal/Quantum/Main.lean)

```lean
∀ {d : ℕ} [inst : NeZero d] {ε : ℝ},
  Quantum.DSWLemma7 →
    Quantum.DSWCorollary10 →
      3 ≤ d →
        0 < ε →
          ε ≤ 1 / (4 * ↑d * (↑d - 1)) →
            ∀ (n : ℕ),
              0 < n →
                ∀ {M R K : Type} [inst_1 : Fintype M] [Nonempty M] [inst_3 : Fintype R]
                  [inst_4 : DecidableEq R] [inst_5 : Fintype K]
                  (C : Quantum.OrdinaryCode (Quantum.NearPower d ε n) M R K),
                  Quantum.normalizedBits (Fintype.card M) n ≤ Real.logb 2 (5 / 2) ∧
                    Quantum.normalizedBits (d ^ n) n = Real.logb 2 ↑d
```

### [Quantum.intersection_exact](../formal/Quantum/Intersection.lean)

```lean
∀ (k : ℕ),
  Quantum.OperatorSystem (Quantum.firstHyperplane k) ∧
    Quantum.OperatorSystem (Quantum.secondHyperplane k) ∧
      Quantum.theta (Quantum.firstHyperplane k) = 2 ∧
        Quantum.theta (Quantum.secondHyperplane k) = 2 ∧
          Quantum.theta (Quantum.firstHyperplane k ⊓ Quantum.secondHyperplane k) = ↑k + 3
```

## Paper 20 (R01)

### [Seven.Tower.first_pair_step](../formal/Tower/Kummer.lean)

```lean
∀ {A B : Type} [inst : AddCommGroup A] [inst_1 : AddCommGroup B] [inst_2 : Fintype (Seven.Tower.Two A)]
  [inst_3 : Fintype (Seven.Tower.Two B)] [inst_4 : Fintype A] (r : ℕ) (u v : Bool),
  Seven.Tower.KummerCount A r (Seven.Tower.Matrix.ways (Seven.Tower.packetColumns u v).1 0) →
    Seven.Tower.KummerCount B r (Seven.Tower.Matrix.ways (Seven.Tower.packetColumns u v).2.1 0) →
      (∀ (x : B), ∃ n, 2 ^ n • x = 0) →
        ∀ (f : A →+ B) (g : B →+ A),
          (∀ (x : A), g (f x) = 2 • x) →
            r = 0 ∧
              (∀ (x : B), x = 0) ∧
                (∀ (x : A), x + x = 0) ∧ Fintype.card A = 2 ^ (Seven.Tower.packetColumns u v).2.2
```

### [Seven.Tower.layer_from_norm_steps](../formal/Tower/Combined.lean)

```lean
∀ {m : ℕ} {T C P : Type} [inst : AddCommGroup T] [inst_1 : AddCommGroup C] [inst_2 : AddCommGroup P]
  [inst_3 : Fintype T] (D : Seven.Tower.Order.NormSteps m),
  Fintype.card T = D.layer m ∅ →
    ∀ (norms : T →+ Seven.Tower.Height.High × C) (res : Seven.Tower.Height.High × C →+ T)
      (W : Seven.Characters.TraceWitness (m + 2) norms res) (labels : Seven.Tower.Height.V →+ T)
      (ev : T →+ Seven.Tower.Height.V),
      (∀ (c : C), c + c = 0) →
        (∀
            (w :
              (Seven.Tower.Height.Bit × Seven.Tower.Height.Bit) ×
                (Seven.Tower.Height.Bit × Seven.Tower.Height.Bit) ×
                  Seven.Tower.Height.Bit × Seven.Tower.Height.Bit),
            res (Seven.Tower.Height.encode w, 0) = labels (Seven.Tower.Height.merge w)) →
          Function.Injective ⇑labels →
            ∀ (source : Seven.Tower.Height.High × C →+ Seven.Tower.Height.High × C →+ P)
              (target : T →+ T →+ P) (inc : Seven.Tower.Height.Bit →+ P),
              Function.Injective ⇑inc →
                (∀
                    (w :
                      (Seven.Tower.Height.Bit × Seven.Tower.Height.Bit) ×
                        (Seven.Tower.Height.Bit × Seven.Tower.Height.Bit) ×
                          Seven.Tower.Height.Bit × Seven.Tower.Height.Bit)
                    (s : Seven.Tower.Height.High × C),
                    (source (Seven.Tower.Height.encode w, 0)) s =
                      inc (Seven.Characters.doubledPair w (Seven.Tower.Height.halfBits s.1))) →
                  (∀ (s : Seven.Tower.Height.High × C) (t : T),
                      (source s) (norms t) = (target (res s)) t) →
                    (∀ (t₀ : T), (∀ (t : T), (target t₀) t = 0) → t₀ = 0) →
                      (∀ (t : T), (target (labels (1, 0, 0))) t = inc (ev t).1) →
                        (∀ (t : T), (target (labels (0, 1, 0))) t = inc (ev t).2.1) →
                          (∀ (t : T), (target (labels (0, 0, 1))) t = inc (ev t).2.2) →
                            ∀ {ι : Type} {U : ι → Type} [inst_4 : (i : ι) → AddCommGroup (U i)]
                              (f : (i : ι) → U i →+ T) (e : ι → ℕ),
                              (∀ (i : ι), e i < m + 2) →
                                (∀ (i : ι), Seven.Tower.LowTrace (e i)) →
                                  Fintype.card T = 2 ^ ((8 * (m + 2) - 6) * 2 ^ m + 8) ∧
                                    (∀ (t : T), 2 ^ (m + 4) • t = 0) ∧
                                      Nonempty
                                          (↥(nsmulAddMonoidHom (2 ^ (m + 3))).range ≃+
                                            Seven.Tower.Height.Bit × Seven.Tower.Height.Bit) ∧
                                        ∃ t, addOrderOf t = 2 ^ (m + 4) ∧ t ∉ ⨆ i, (f i).range
```

### [Seven.Characters.rank_zero_of_twists](../formal/Tower/Rank.lean)

```lean
∀ {n : ℕ} {A : Type} [inst : AddCommGroup A] (act : Seven.Characters.Cube n → A →+ A),
  act 0 = AddMonoidHom.id A →
    (∀ (g h : Seven.Characters.Cube n) (t : A), (act g) ((act h) t) = (act (g + h)) t) →
      ∀ {X : Seven.Characters.Cube n → Type}
        [inst_1 : (a : Seven.Characters.Cube n) → AddCommGroup (X a)]
        (inc : (a : Seven.Characters.Cube n) → X a →+ A),
        (∀ (a : Seven.Characters.Cube n) (t : A),
            (∀ (g : Seven.Characters.Cube n), (act g) t = Seven.Characters.entry a g • t) →
              t ∈ (inc a).range) →
          (∀ (a : Seven.Characters.Cube n), Module.rank ℤ (X a) = 0) → Module.rank ℤ A = 0
```

### [Seven.Descent.archived_projections](../formal/Descent/Main.lean)

```lean
∀ {r : Seven.Descent.Run},
  r ∈ Seven.Descent.Archive.allRuns →
    ∀ {row : Seven.Descent.LocalRow},
      row ∈ r.localRows →
        ∃ w g l, Seven.Descent.MaskSource r row w g l ∧ Seven.Descent.Projected row w g l
```

### [Seven.Descent.archived_mask_kernel](../formal/Descent/Main.lean)

```lean
∀ {r : Seven.Descent.Run},
  r ∈ Seven.Descent.Archive.allRuns →
    ∀ (f : Fin r.columns.length → Bool),
      Seven.Descent.evalColumns r.columns f = 0 ↔
        ∀ row ∈ r.localRows,
          ∃ w g l,
            Seven.Descent.MaskSource r row w g l ∧
              Seven.Descent.Projected row w g l ∧
                Seven.Descent.evalList g (List.ofFn f) ∈ Seven.Descent.spanOf w
```

### [Seven.Descent.archived_solution_counts](../formal/Descent/Selection.lean)

```lean
∀ {r : Seven.Descent.Run},
  r ∈ Seven.Descent.Archive.allRuns → Fintype.card (Seven.Descent.Solutions r.columns 0) = 2 ^ r.nullity
```

### [Seven.Richelot.dual_change](../formal/Tower/Richelot.lean)

```lean
∀ {K : Type} [inst : Field K] [CharZero K] (d s u y : K),
  s ^ 2 = 3 →
    d ≠ 0 →
      (3 * y ^ 2 = Seven.Richelot.product d s u / Seven.Richelot.determinant d s ^ 3 ↔
        (36 * (12 * d) * y) ^ 2 = d * Seven.Richelot.neighbor (-3 * (2 * u + 1)))
```

### [Seven.Tower.Packets.all_pairs](../formal/Tower/Packets.lean)

```lean
∀ {X Y : Type} (old : Y → Bool → Bool → Prop) (p q : Y → Bool) {A B : Type} [inst : AddCommGroup A]
  [inst_1 : AddCommGroup B] [inst_2 : Fintype A] [inst_3 : Fintype (Seven.Tower.Two A)]
  [inst_4 : Fintype (Seven.Tower.Two B)] (u v : Bool) (m r : ℕ) (good : X → Bool → Prop),
  Nat.card (Seven.Tower.Packets.JBase good) =
      Seven.Tower.Matrix.ways (Seven.Tower.packetColumns u v).1 0 →
    Nat.card (Seven.Tower.Packets.BBase old p q) =
        Seven.Tower.Matrix.ways (Seven.Tower.packetColumns u v).2.1 0 →
      ∀ (w : Bool → Y),
        Function.Injective w →
          (∀ (i : Bool), old (w i) false false ∧ p (w i) = false ∧ q (w i) = false) →
            Seven.Tower.KummerCount A r (Nat.card (Seven.Tower.Packets.JRows good m)) →
              Seven.Tower.KummerCount B r (Nat.card (Seven.Tower.Packets.BRows old p q m)) →
                (∀ (x : B), ∃ n, 2 ^ n • x = 0) →
                  ∀ (f : A →+ B) (g : B →+ A),
                    (∀ (x : A), g (f x) = 2 • x) →
                      r = 0 ∧
                        (∀ (x : B), x = 0) ∧
                          (∀ (x : A), x + x = 0) ∧
                            Fintype.card A = 2 ^ ((Seven.Tower.packetColumns u v).2.2 + 2 * m)
```

### [Seven.Tower.Plane.Cross.group_four](../formal/Tower/TransferSeed.lean)

```lean
∀ {A B P : Type} [inst : AddCommGroup A] [inst_1 : AddCommGroup B] [inst_2 : AddCommGroup P]
  (C : Seven.Tower.Plane.Cross B P) [inst_3 : Fintype (Seven.Tower.Two B)]
  [inst_4 : Fintype (Seven.Tower.Two A)] {r : ℕ},
  Seven.Tower.KummerCount A r 8 →
    Seven.Tower.KummerCount B r 8 →
      (∀ (b : B), ∃ n, 2 ^ n • b = 0) →
        ∀ (f : A →+ B) (g : B →+ A),
          Function.Injective ⇑g →
            (∀ (a : A), g (f a) = 2 • a) →
              ∀ (pairA : A →+ A →+ P),
                (∀ (a : A), (∀ (t : A), (pairA a) t = 0) → a = 0) →
                  (∀ (b : B) (t : A), (C.pair b) (f t) = (pairA (g b)) t) →
                    r = 0 ∧ Nat.card A = 16 ∧ Nonempty (ZMod 4 × ZMod 4 ≃+ A)
```

### [Seven.Tower.Seed.P71.no_roots](../formal/Tower/Place71.lean)

```lean
∀ (x : ZMod 71), Seven.Tower.Seed.P71.left x ≠ 0 ∧ Seven.Tower.Seed.P71.right x ≠ 0
```

### [Seven.Tower.Seed.same_lift](../formal/Tower/SeedLifts.lean)

```lean
∃ z,
  (Polynomial.aeval z) Seven.Tower.Seed.octicPoly = 0 ∧
    PadicInt.toZMod z = 48048 ∧
      Seven.Tower.Seed.ResidueNonSquare ((Polynomial.aeval z) Seven.Tower.Seed.numCPoly)
          Seven.Tower.Seed.denC ∧
        Seven.Tower.Seed.ResidueNonSquare ((Polynomial.aeval z) Seven.Tower.Seed.numLPoly)
          Seven.Tower.Seed.denL
```

### [Seven.Tower.Seed.two_lifts](../formal/Tower/SeedLifts.lean)

```lean
∃ z w,
  z ≠ w ∧
    (Polynomial.aeval z) Seven.Tower.Seed.octicPoly = 0 ∧
      (Polynomial.aeval w) Seven.Tower.Seed.octicPoly = 0 ∧
        Seven.Tower.Seed.ResidueNonSquare ((Polynomial.aeval z) Seven.Tower.Seed.numCPoly)
            Seven.Tower.Seed.denC ∧
          Seven.Tower.Seed.ResidueNonSquare ((Polynomial.aeval w) Seven.Tower.Seed.numCPoly)
            Seven.Tower.Seed.denC
```

### [Seven.Tower.Seed.dyadic_cubic](../formal/Tower/Dyadic.lean)

```lean
∃ t, Seven.Tower.Seed.cub t = 0 ∧ (PadicInt.toZModPow 7) t = -3 ∧ ∃ s, t = 13 * s ^ 2 ∧ IsUnit s
```

### [Seven.Tower.Seed.dyadic_ratio](../formal/Tower/Dyadic.lean)

```lean
∃ r,
  19 * r ^ 2 = 1027 ∧
    (PadicInt.toZModPow 3) r = 1 ∧ (PadicInt.toZModPow 11) (-262656 * r - 10621440) = 1024
```

### [Seven.Tower.Primes.Data.tower](../formal/Tower/Fields.lean)

```lean
∀ (D : Seven.Tower.Primes.Data),
  ¬D.good 85121 →
    Monotone D.K ∧
      (∀ (n : ℕ), Module.finrank ℚ ↥(D.K n) = 2 ^ n) ∧
        (∀ (n : ℕ), D.radical n ∉ D.K n ∧ D.radical n ∈ D.K (n + 1)) ∧
          D.radicand 0 = -79 ∧ D.radicand 1 = -1617299 ∧ D.radicand 2 = 941257
```

### [Seven.Tower.Primes.Data.rank_at_level](../formal/Tower/Twists.lean)

```lean
∀ (D : Seven.Tower.Primes.Data) {A : Type} [inst : AddCommGroup A],
  ¬D.good 85121 →
    ∀ (n : ℕ) (act : Gal(↥(D.K n)/ℚ) → A →+ A),
      act 1 = AddMonoidHom.id A →
        (∀ (σ τ : Gal(↥(D.K n)/ℚ)) (t : A), (act σ) ((act τ) t) = (act (σ * τ)) t) →
          ∀ {X : ℚ → Type} [inst_1 : (d : ℚ) → AddCommGroup (X d)]
            (inc : (a : Seven.Characters.Cube n) → X (D.twist a) →+ A),
            (∀ (a : Seven.Characters.Cube n) (t : A),
                (∀ (σ : Gal(↥(D.K n)/ℚ)) (e : ℤ),
                    σ (D.generator a) = ↑e * D.generator a → (act σ) t = e • t) →
                  t ∈ (inc a).range) →
              (∀ (a : Seven.Characters.Cube n), Module.rank ℤ (X (D.twist a)) = 0) → Module.rank ℤ A = 0
```

### [Seven.Tower.Primes.Data.quartic_degree](../formal/Tower/Quartic.lean)

```lean
∀ (D : Seven.Tower.Primes.Data),
  ¬D.good 85121 →
    ∀ (n : ℕ) (x : Seven.Tower.Primes.Data.L),
      Seven.Tower.Primes.Data.quartic x = 0 →
        Module.finrank ℚ ↥(Seven.Radicals.ext (D.K n) x) = 4 * 2 ^ n
```

### [Seven.Tower.Primes.Data.quartic_labels](../formal/Tower/Labels.lean)

```lean
∀ (D : Seven.Tower.Primes.Data),
  ¬D.good 85121 →
    ∀ (n : ℕ) (x : Seven.Tower.Primes.Data.L),
      Seven.Tower.Primes.Data.quartic x = 0 →
        ∀ (a b d : Bool),
          ∀ z ∈ Seven.Radicals.ext (D.K n) x,
            z ^ 2 =
                (algebraMap ℚ Seven.Tower.Primes.Data.L) (Seven.Tower.Primes.Data.label a b false d) →
              a = false ∧ b = false ∧ d = false
```

### [Seven.Tower.Primes.Data.mixed](../formal/Tower/Mixed.lean)

```lean
∀ (D : Seven.Tower.Primes.Data),
  ¬D.good 85121 →
    ∀ (n : ℕ) (z : Seven.Tower.Primes.Data.L),
      Seven.Tower.Primes.Data.originalModel z = 0 →
        ∀ (a b c : Bool),
          ∀ y ∈ Seven.Radicals.ext (D.K n) z,
            (y ^ 2 =
                (algebraMap ℚ Seven.Tower.Primes.Data.L)
                    (Seven.Tower.Primes.Data.label a b false false) *
                  if c = true then 2 - z ^ 2 else 1) →
              a = false ∧ b = false ∧ c = false
```

### [Seven.Tower.Primes.Data.no_branch](../formal/Tower/Branch.lean)

```lean
∀ (D : Seven.Tower.Primes.Data),
  ¬D.good 85121 →
    ∀ (n : ℕ) (z : Seven.Tower.Primes.Data.L),
      Seven.Tower.Primes.Data.originalModel z = 0 →
        ∀ (a b c : Bool),
          ∀ y ∈ Seven.Radicals.ext (D.K n) z,
            y ^ 2 ≠
              ((algebraMap ℚ Seven.Tower.Primes.Data.L) (Seven.Tower.Primes.Data.label a b false false) *
                  if c = true then 2 - z ^ 2 else 1) *
                -Seven.Tower.Primes.Data.theta z
```

### [Seven.Tower.Seed.split85121](../formal/Tower/SplitPlaces.lean)

```lean
∀ {p : ℕ} [inst : Fact (Nat.Prime p)], p ∈ [2, 5, 11, 13, 17, 19, 41, 79] → IsSquare 85121
```

### [Seven.Tower.Seed.inert85121](../formal/Tower/SplitPlaces.lean)

```lean
∀ {p : ℕ} [inst : Fact (Nat.Prime p)], p = 3 ∨ p = 71 → ¬IsSquare 85121
```

### [Seven.Tower.Seed.splitPair](../formal/Tower/SplitPlaces.lean)

```lean
∀ {p : ℕ} [inst : Fact (Nat.Prime p)], p ∈ [2, 3, 11, 71] → IsSquare 941257
```

### [Seven.Descent.FirstPair.norm_gammaP](../formal/Descent/FirstPairField.lean)

```lean
(Algebra.norm ℚ) ↑Seven.Descent.FirstPair.gammaP = 797 ^ 2
```

### [Seven.Descent.FirstPair.norm_gammaQ](../formal/Descent/FirstPairField.lean)

```lean
(Algebra.norm ℚ) ↑Seven.Descent.FirstPair.gammaQ = 1181 ^ 2
```

### [Seven.Descent.FirstPair.seed_rows](../formal/Descent/FirstPairRows.lean)

```lean
∀ (a b c d eP eQ xP xQ : Bool),
  Seven.Tower.rowTest a b eP xP
        (Seven.Descent.FirstPair.chi (Seven.Descent.FirstPair.P₀.map Seven.Descent.FirstPair.mateP)⁻¹)
        (Seven.Descent.FirstPair.chi
          (Seven.Descent.FirstPair.P₀.map Seven.Descent.FirstPair.unitP /
            Seven.Descent.FirstPair.P₀.map Seven.Descent.FirstPair.mateP))
        (xQ &&
          Seven.Descent.FirstPair.bit (Seven.Descent.FirstPair.principal Seven.Descent.FirstPair.gammaP)
            Seven.Descent.FirstPair.gammaQ) ∧
      Seven.Tower.rowTest c d eQ xQ
        (Seven.Descent.FirstPair.chi (Seven.Descent.FirstPair.Q₀.map Seven.Descent.FirstPair.mateQ)⁻¹)
        (Seven.Descent.FirstPair.chi
          (Seven.Descent.FirstPair.Q₀.map Seven.Descent.FirstPair.adjustedQ /
            Seven.Descent.FirstPair.Q₀.map Seven.Descent.FirstPair.mateQ))
        (xP &&
          Seven.Descent.FirstPair.bit (Seven.Descent.FirstPair.principal Seven.Descent.FirstPair.gammaQ)
            Seven.Descent.FirstPair.gammaP) ↔
    (eP = (a ^^ b) ∧ xQ = a) ∧ eQ = (c ^^ d) ∧ xP = c
```

### [Seven.Descent.FirstPair.first_pair_fields](../formal/Descent/FirstPair.lean)

```lean
∀ (I : Ideal Seven.Descent.FirstPair.O),
  I.IsPrime →
    797 ∈ I ∨ 1181 ∈ I →
      IsDomain (Seven.Descent.FirstPair.completeAt I) ∧
        ∀ (x : Seven.Descent.FirstPair.O),
          Seven.Descent.FirstPair.FieldSquare I x ↔ Seven.Descent.FirstPair.LocalSquare I x
```

### [Seven.Descent.FirstPair.unique_products](../formal/Descent/FirstPair.lean)

```lean
∀ (i j : Bool),
  ((∀ (I : Ideal Seven.Descent.FirstPair.O),
        I.IsPrime →
          797 ∈ I →
            Seven.Descent.FirstPair.FieldSquare I
              (Seven.Descent.FirstPair.gammaP *
                Seven.Descent.FirstPair.choiceProduct Seven.Descent.FirstPair.traceP i j)) ↔
      i = false ∧ j = true) ∧
    ((∀ (I : Ideal Seven.Descent.FirstPair.O),
        I.IsPrime →
          1181 ∈ I →
            Seven.Descent.FirstPair.FieldSquare I
              (Seven.Descent.FirstPair.gammaQ *
                Seven.Descent.FirstPair.choiceProduct Seven.Descent.FirstPair.traceQ i j)) ↔
      i = true ∧ j = true)
```

### [Seven.Descent.FirstPair.lambda_bits](../formal/Descent/FirstPairRows.lean)

```lean
Seven.Descent.FirstPair.chi (Seven.Descent.FirstPair.P₀.map Seven.Descent.FirstPair.ratioP)⁻¹ = false ∧
  Seven.Descent.FirstPair.chi (Seven.Descent.FirstPair.Q₀.map Seven.Descent.FirstPair.ratioQ)⁻¹ = false
```

### [Seven.Descent.FirstPair.old_corrections](../formal/Descent/FirstPairArchive.lean)

```lean
∀ row ∈ Seven.Descent.FirstPair.oldRows,
  ∃ w g l,
    Seven.Descent.MaskSource Seven.Descent.Archive.B5 row w g l ∧
      Seven.Descent.Projected row w g l ∧
        ∀ (q : Bool),
          List.count (Seven.Descent.evalList g (Seven.Descent.FirstPair.correctionSelection q))
              (Seven.Descent.spanOf w) =
            1
```

### [Seven.Tower.Primes.Data.twist_decomposition](../formal/Tower/TwistParameters.lean)

```lean
∀ (F : Seven.Tower.Primes.Data) {m : ℕ} (a : Seven.Characters.Cube (m + 2)),
  F.twist a =
      ↑(Seven.Tower.Primes.Data.baseRun (Seven.Tower.Primes.Data.firstBit a)
              (Seven.Tower.Primes.Data.secondBit a)).twist *
        ∏ i ∈ Seven.Tower.Primes.Data.pairs a, ↑(F.P ↑i) * ↑(F.Q ↑i) ∧
    Seven.Tower.Primes.Data.pairCount a = (Seven.Tower.Primes.Data.pairs a).card
```

### [Seven.Tower.Primes.Data.twist_first_pair](../formal/Tower/TwistParameters.lean)

```lean
∀ (F : Seven.Tower.Primes.Data) (a : Seven.Characters.Cube 3),
  Seven.Tower.Primes.Data.pairCount a = 1 →
    F.twist a =
      ↑(Seven.Tower.Primes.Data.pairRun (Seven.Tower.Primes.Data.firstBit a)
            (Seven.Tower.Primes.Data.secondBit a)).twist
```

### [Seven.Tower.LocalGlobal.selmer_count](../formal/Tower/PointIndex.lean)

```lean
∀ {V : Type u_1} {G H T M : Type} [inst : AddCommGroup G] [inst_1 : AddCommGroup H]
  [inst_2 : AddCommGroup T] [inst_3 : AddCommGroup M] [Finite T] {L : V → Type u_2}
  [inst_5 : (v : V) → AddCommGroup (L v)] (loc : (v : V) → G →+ L v)
  [inst_6 : Fintype (Seven.Tower.Two ↥(Seven.Tower.LocalGlobal.primary loc))] (r : ℕ)
  (e : M ≃+ (Fin r → ℤ) × T),
  Nat.card (Seven.Tower.Two T) = 2 →
    ∀ (i : M →+ H) (δ : H →+ G),
      i.ker = (nsmulAddMonoidHom 2).range →
        i.range = δ.ker →
          (∀ (x : G), x ∈ δ.range ↔ 2 • x = 0) →
            ∀ (columns : List ℕ)
              (mat : ↥(Seven.Tower.LocalGlobal.selmer loc δ) ≃ Seven.Descent.Solutions columns 0),
              Seven.Tower.KummerCount (↥(Seven.Tower.LocalGlobal.primary loc)) r
                (Seven.Tower.Matrix.ways columns 0)
```

### [Seven.Tower.LocalGlobal.onto](../formal/Tower/Selmer.lean)

```lean
∀ {V : Type u_1} {G H : Type} [inst : AddCommGroup G] [inst_1 : AddCommGroup H] {L : V → Type u_2}
  [inst_2 : (v : V) → AddCommGroup (L v)] (loc : (v : V) → G →+ L v) (δ : H →+ G)
  (range2 : ∀ (x : G), x ∈ δ.range ↔ 2 • x = 0),
  Function.Surjective ⇑(Seven.Tower.LocalGlobal.restrict loc δ range2)
```

### [Seven.Tower.LocalGlobal.exact_kernel](../formal/Tower/Selmer.lean)

```lean
∀ {V : Type u_1} {G H : Type} [inst : AddCommGroup G] [inst_1 : AddCommGroup H] {L : V → Type u_2}
  [inst_2 : (v : V) → AddCommGroup (L v)] (loc : (v : V) → G →+ L v) (δ : H →+ G)
  (range2 : ∀ (x : G), x ∈ δ.range ↔ 2 • x = 0),
  (Seven.Tower.LocalGlobal.includeKernel loc δ).range =
    (Seven.Tower.LocalGlobal.restrict loc δ range2).ker
```

### [Seven.Tower.SignAction.start](../formal/Tower/ArithmeticFrob.lean)

```lean
∀ (N : IntermediateField ℚ Seven.Tower.Primes.Data.L) [FiniteDimensional ℚ ↥N] [IsGalois ℚ ↥N]
  (ι : Seven.Descent.FirstPair.K →ₐ[ℚ] Seven.Tower.Primes.Data.L),
  (∀ (x : Seven.Descent.FirstPair.K), ι x ∈ N) → (∃ z, IsPrimitiveRoot z 19 ∧ ↑z ∈ N) → ∃ D, D.incl = ι
```

### [Seven.Tower.SignAction.prime_theorem](../formal/Tower/PrimeTheorem.lean)

```lean
∀ {N : IntermediateField ℚ Seven.Tower.Primes.Data.L} [FiniteDimensional ℚ ↥N] [inst : IsGalois ℚ ↥N]
  (D : Seven.Tower.SignAction.SeedInput N),
  D.fixed.Unramified →
    ∀ {S : Finset Seven.Tower.SignAction.LocalSymbol},
      D.fixed.RayLaw S →
        Seven.Tower.SignAction.ProductLaw S →
          Seven.Tower.SignAction.Chebotarev →
            ∃ A F,
              (∀ (p : ℕ), F.good p ↔ D.fixed.good p) ∧
                (∀ (i j : ℕ), F.edge i j = Seven.Tower.SignAction.cross (A.a i) j) ∧
                  (∀ (p : ℕ), F.good p → D.fixed.Presents p (A.a p)) ∧
                    ¬F.good 85121 ∧
                      (∀ (i : ℕ), F.P i < F.Q i ∧ F.Q i < F.P (i + 1)) ∧
                        ∀ (i j : ℕ), Seven.Tower.SignAction.cross (A.a (F.P i)) (F.Q j) = decide (i ≤ j)
```

### [Seven.Tower.SignAction.Fixed.marked](../formal/Tower/OldCharacters.lean)

```lean
∀ {N : IntermediateField ℚ Seven.Tower.Primes.Data.L} [FiniteDimensional ℚ ↥N] [IsGalois ℚ ↥N]
  (T : Seven.Tower.SignAction.Fixed N),
  T.Anchored →
    T.HasRoot Seven.Descent.FirstPair.theta →
      ∀ {p : ℕ} {P : Ideal ↥Seven.Tower.SignAction.O} {c : Bool},
        T.good p →
          Seven.Tower.SignAction.AtPrime N p P (T.frob c) →
            Seven.Descent.FirstPair.SquareAt (T.contracted P) Seven.Descent.FirstPair.theta
```

### [Seven.Tower.SignAction.Fixed.old_symbol](../formal/Tower/OldCharacters.lean)

```lean
∀ {N : IntermediateField ℚ Seven.Tower.Primes.Data.L} [FiniteDimensional ℚ ↥N] [IsGalois ℚ ↥N]
  (T : Seven.Tower.SignAction.Fixed N),
  T.Anchored →
    ∀ {x : NumberField.RingOfIntegers Seven.Descent.FirstPair.K} {p : ℕ}
      {P : Ideal ↥Seven.Tower.SignAction.O} {c : Bool},
      T.good p →
        Seven.Tower.SignAction.AtPrime N p P (T.frob c) →
          T.HasRoot x →
            ¬↑p ∣ (Algebra.norm ℤ) x →
              ¬↑(Seven.Tower.SignAction.seed c) ∣ (Algebra.norm ℤ) x →
                Seven.Tower.SignAction.nonsquare (T.contracted P) x =
                  Seven.Tower.SignAction.nonsquare
                    (Seven.Descent.FirstPair.principal (Seven.Tower.SignAction.initial c)) x
```

### [Seven.Tower.Diagonal.not_two](../formal/Tower/ReducedParity.lean)

```lean
∀ {A P : Type} [inst : AddCommGroup A] [inst_1 : AddCommGroup P] [Fintype A],
  (∀ (x : A), ∃ k, 2 ^ k • x = 0) →
    ∀ (pair : A →+ A →+ P),
      (∀ (x : A), (pair x) x = 0) →
        (∀ (x : A), x ≠ 0 → ∃ y, (pair x) y ≠ 0) → Nat.card (Seven.Tower.Two A) ≠ 2
```

### [Seven.Tower.Diagonal.obstruction](../formal/Tower/ReducedOrder.lean)

```lean
∀ {A B : Type} [inst : AddCommGroup A] [inst_1 : AddCommGroup B] (D : Seven.Tower.Diagonal.Reduced A)
  (E : Seven.Tower.Diagonal.Reduced B) (r : ℕ),
  Nat.card D.kerTwo = Nat.card E.kerTwo →
    8 = 2 ^ (r + 1) * Nat.card (Seven.Tower.Two A) →
      4 = 2 ^ (r + 1) * Nat.card (Seven.Tower.Two B) → False
```

### [Seven.Tower.Diagonal.all](../formal/Tower/DiagonalControl.lean)

```lean
∀ (D : Seven.Tower.Primes.Data) (diag : ℕ → Bool),
  diag 797 = false →
    diag 1181 = false →
      (∀ (i j : ℕ),
          D.good i →
            D.good j →
              D.side i = D.side j →
                i ≠ j → D.edge i j = false → Nonempty (Seven.Tower.Diagonal.Pair (diag i) (diag j))) →
        ∀ (i : ℕ), D.good i → diag i = false
```

### [Seven.Descent.Global.class_one](../formal/Descent/GlobalClass.lean)

```lean
∀ (a : Seven.Descent.Side), NumberField.classNumber (Seven.Descent.Global.K a) = 1
```

### [Seven.Descent.Global.matrix_test](../formal/Descent/GlobalSelmer.lean)

```lean
∀ {r : Seven.Descent.Run} {H G : Type} [inst : AddCommGroup H] [inst_1 : AddCommGroup G]
  {L : Seven.Descent.Global.PlaceQ → Type u_1}
  [inst_2 : (v : Seven.Descent.Global.PlaceQ) → AddCommGroup (L v)]
  {loc : (v : Seven.Descent.Global.PlaceQ) → G →+ L v} {δ : H →+ G}
  (hr : r ∈ Seven.Descent.Archive.allRuns) (D : Seven.Descent.Global.DescentMaps loc δ r)
  (b : Fin r.columns.length → Bool),
  Seven.Descent.evalColumns r.columns b = 0 ↔
    ∀ row ∈ r.localRows,
      (Seven.Descent.Global.localize r.side row.place) ↑((Seven.Descent.Global.globalBasis hr) b) ∈
        D.kummer row.place
```

### [Seven.Descent.Global.actual_count](../formal/Descent/GlobalSelmer.lean)

```lean
∀ {r : Seven.Descent.Run} {H G : Type} [inst : AddCommGroup H] [inst_1 : AddCommGroup G]
  {L : Seven.Descent.Global.PlaceQ → Type u_1}
  [inst_2 : (v : Seven.Descent.Global.PlaceQ) → AddCommGroup (L v)]
  {loc : (v : Seven.Descent.Global.PlaceQ) → G →+ L v} {δ : H →+ G} {T M : Type}
  [inst_3 : AddCommGroup T] [inst_4 : AddCommGroup M] [Finite T]
  [inst_6 : Fintype (Seven.Tower.Two ↥(Seven.Tower.LocalGlobal.primary loc))],
  r ∈ Seven.Descent.Archive.allRuns →
    ∀ (D : Seven.Descent.Global.DescentMaps loc δ r) (rank : ℕ) (e : M ≃+ (Fin rank → ℤ) × T),
      Nat.card (Seven.Tower.Two T) = 2 →
        ∀ (i : M →+ H),
          i.ker = (nsmulAddMonoidHom 2).range →
            i.range = δ.ker →
              (∀ (x : G), x ∈ δ.range ↔ 2 • x = 0) →
                Seven.Tower.KummerCount (↥(Seven.Tower.LocalGlobal.primary loc)) rank (2 ^ r.nullity)
```

### [Seven.Tower.Norm.Inputs.final_card](../formal/Tower/NormSteps.lean)

```lean
∀ {D : Seven.Tower.Primes.Data} {X : ℕ → ℚ → Type} [inst : (n : ℕ) → (d : ℚ) → AddCommGroup (X n d)]
  {m : ℕ},
  Seven.Tower.Norm.Inputs D X m →
    ¬D.good 85121 → Nat.card (X (m + 2) 1) = 2 ^ ((8 * (m + 2) - 6) * 2 ^ m + 8)
```

### [Seven.Tower.Norm.Inputs.top_bridge](../formal/Tower/NormSteps.lean)

```lean
∀ {D : Seven.Tower.Primes.Data} {X : ℕ → ℚ → Type} [inst : (n : ℕ) → (d : ℚ) → AddCommGroup (X n d)]
  {m : ℕ} (H : Seven.Tower.Norm.Inputs D X m) (avoid : ¬D.good 85121) [inst_1 : Fintype (X (m + 2) 1)],
  Fintype.card (X (m + 2) 1) = (H.steps avoid).layer m ∅
```

### [Seven.Tower.Primes.Data.rank_from_descent](../formal/Tower/RationalRank.lean)

```lean
∀ {u v : Bool} {j r : ℕ}, Seven.Tower.Primes.Data.DescentAt u v j r → r = 0
```

### [Seven.Tower.Primes.Data.detect_injective](../formal/Tower/Conclusion.lean)

```lean
∀ (F : Seven.Tower.Primes.Data),
  ¬F.good 85121 →
    ∀ (n : ℕ) (z : Seven.Tower.Primes.Data.L),
      Seven.Tower.Primes.Data.originalModel z = 0 →
        ∀ {T : Type} [inst : AddCommGroup T] (labels : Seven.Tower.Height.V →+ T),
          F.Detect n z labels → Function.Injective ⇑labels
```

### [Seven.Tower.Primes.Data.tower_conclusion](../formal/Tower/Conclusion.lean)

```lean
∀ (F : Seven.Tower.Primes.Data),
  ¬F.good 85121 →
    ∀ (m : ℕ) (z : Seven.Tower.Primes.Data.L),
      Seven.Tower.Primes.Data.originalModel z = 0 →
        ∀ {A : Type} [inst : AddCommGroup A] (act : Gal(↥(F.K (m + 2))/ℚ) → A →+ A),
          act 1 = AddMonoidHom.id A →
            (∀ (σ τ : Gal(↥(F.K (m + 2))/ℚ)) (t : A), (act σ) ((act τ) t) = (act (σ * τ)) t) →
              ∀ {X : ℚ → Type} [inst_1 : (d : ℚ) → AddCommGroup (X d)]
                (emb : (a : Seven.Characters.Cube (m + 2)) → X (F.twist a) →+ A),
                (∀ (a : Seven.Characters.Cube (m + 2)) (t : A),
                    (∀ (σ : Gal(↥(F.K (m + 2))/ℚ)) (e : ℤ),
                        σ (F.generator a) = ↑e * F.generator a → (act σ) t = e • t) →
                      t ∈ (emb a).range) →
                  ∀ [∀ (d : ℚ), Module.Finite ℤ (X d)],
                    (∀ (a : Seven.Characters.Cube (m + 2)),
                        Seven.Tower.Primes.Data.DescentAt (Seven.Tower.Primes.Data.firstBit a)
                          (Seven.Tower.Primes.Data.secondBit a) (Seven.Tower.Primes.Data.pairCount a)
                          (Module.finrank ℤ (X (F.twist a)))) →
                      ∀ {T C P : Type} [inst_3 : AddCommGroup T] [inst_4 : AddCommGroup C]
                        [inst_5 : AddCommGroup P] [inst_6 : Fintype T]
                        (D : Seven.Tower.Order.NormSteps m),
                        Fintype.card T = D.layer m ∅ →
                          ∀ (norms : T →+ Seven.Tower.Height.High × C)
                            (res : Seven.Tower.Height.High × C →+ T)
                            (W : Seven.Characters.TraceWitness (m + 2) norms res)
                            (labels : Seven.Tower.Height.V →+ T) (ev : T →+ Seven.Tower.Height.V),
                            (∀ (c : C), c + c = 0) →
                              (∀
                                  (w :
                                    (Seven.Tower.Height.Bit × Seven.Tower.Height.Bit) ×
                                      (Seven.Tower.Height.Bit × Seven.Tower.Height.Bit) ×
                                        Seven.Tower.Height.Bit × Seven.Tower.Height.Bit),
                                  res (Seven.Tower.Height.encode w, 0) =
                                    labels (Seven.Tower.Height.merge w)) →
                                F.Detect (m + 2) z labels →
                                  ∀
                                    (source :
                                      Seven.Tower.Height.High × C →+ Seven.Tower.Height.High × C →+ P)
                                    (target : T →+ T →+ P) (inc : Seven.Tower.Height.Bit →+ P),
                                    Function.Injective ⇑inc →
                                      (∀
                                          (w :
                                            (Seven.Tower.Height.Bit × Seven.Tower.Height.Bit) ×
                                              (Seven.Tower.Height.Bit × Seven.Tower.Height.Bit) ×
                                                Seven.Tower.Height.Bit × Seven.Tower.Height.Bit)
                                          (s : Seven.Tower.Height.High × C),
                                          (source (Seven.Tower.Height.encode w, 0)) s =
                                            inc
                                              (Seven.Characters.doubledPair w
                                                (Seven.Tower.Height.halfBits s.1))) →
                                        (∀ (s : Seven.Tower.Height.High × C) (t : T),
                                            (source s) (norms t) = (target (res s)) t) →
                                          (∀ (t₀ : T), (∀ (t : T), (target t₀) t = 0) → t₀ = 0) →
                                            (∀ (t : T), (target (labels (1, 0, 0))) t = inc (ev t).1) →
                                              (∀ (t : T),
                                                  (target (labels (0, 1, 0))) t = inc (ev t).2.1) →
                                                (∀ (t : T),
                                                    (target (labels (0, 0, 1))) t = inc (ev t).2.2) →
                                                  ∀ {ι : Type} {U : ι → Type}
                                                    [inst_7 : (i : ι) → AddCommGroup (U i)]
                                                    (f : (i : ι) → U i →+ T) (e : ι → ℕ),
                                                    (∀ (i : ι), e i < m + 2) →
                                                      (∀ (i : ι), Seven.Tower.LowTrace (e i)) →
                                                        Module.finrank ℚ ⋯ = 2 ^ (m + 2) ∧
                                                          Module.rank ℤ A = 0 ∧ ⋯ ∧ ⋯
```

### [Seven.Tower.Jacobian.orbit_lc](../formal/Tower/OrbitContinuity.lean)

```lean
∀ (x : Seven.Tower.Jacobian.Pic Seven.Tower.Primes.Data.L),
  IsLocallyConstant fun g => (Seven.Tower.Jacobian.geometric.act g) x
```

### [Seven.Tower.Curves.System.diagonal](../formal/Tower/PacketFamily.lean)

```lean
∀ {B : Seven.Tower.FixedField.Built} {F : Seven.Tower.Uniform.FullPrimeFamily B}
  {T : Seven.Tower.Curves.SeedModel F.family.D false false} (R : Seven.Tower.Curves.System F T) (p : ℕ)
  (hp : F.family.D.good p) (x : Bool), Seven.Tower.Curves.Located R.frames p hp x → x = false
```

### [Seven.Tower.Pairing.PairSeed.global_use](../formal/Tower/SignedGlobal.lean)

```lean
∀ (s : Seven.Tower.Pairing.PairSeed), s.GlobalUse
```

### [Seven.Tower.Pairing.apHalf_raw](../formal/Tower/SignedGraph.lean)

```lean
∀ (s : Seven.Tower.Pairing.PairSeed) (v : Seven.Tower.RationalSites.Place)
  (m : Seven.Tower.RationalSites.completion v) (hm : Seven.Mumford.QPoly.eval m s.halfInput.D = 0),
  (Seven.Tower.Pairing.apHalf s v m hm).raw = Seven.Tower.Pairing.halfRepresentative s v m
```

### [Seven.Tower.Pairing.Comparison.regular](../formal/Tower/SignedApplication.lean)

```lean
∀ {V : Seven.Tower.Isogeny.Concrete} {Kum : Seven.Tower.Isogeny.KummerTheorem}
  {C : Seven.Tower.Curves.Charts V Kum} {I : Seven.Tower.Signed.Involutions}
  (T : Seven.Tower.Pairing.Comparison C I) (s : Seven.Tower.Pairing.PairSeed)
  (hx : (Seven.Tower.Signed.eigen s false).Soluble) (hy : (Seven.Tower.Signed.eigen s true).Soluble),
  Seven.Tower.Pairing.DivisorRule (T.application s hx hy)
```

### [Seven.Tower.Pairing.Comparison.exceptional](../formal/Tower/SignedApplication.lean)

```lean
∀ {V : Seven.Tower.Isogeny.Concrete} {Kum : Seven.Tower.Isogeny.KummerTheorem}
  {C : Seven.Tower.Curves.Charts V Kum} {I : Seven.Tower.Signed.Involutions}
  (T : Seven.Tower.Pairing.Comparison C I) (s : Seven.Tower.Pairing.PairSeed)
  (hx : (Seven.Tower.Signed.eigen s false).Soluble) (hy : (Seven.Tower.Signed.eigen s true).Soluble),
  Seven.Tower.Pairing.ExceptionalRows (T.application s hx hy)
```

### [Seven.Tower.Pairing.Comparison.atSplit](../formal/Tower/SignedSpecial.lean)

```lean
∀ {V : Seven.Tower.Isogeny.Concrete} {Kum : Seven.Tower.Isogeny.KummerTheorem}
  {C : Seven.Tower.Curves.Charts V Kum} {I : Seven.Tower.Signed.Involutions}
  (T : Seven.Tower.Pairing.Comparison C I) (s : Seven.Tower.Pairing.PairSeed)
  (hx : (Seven.Tower.Signed.eigen s false).Soluble) (hy : (Seven.Tower.Signed.eigen s true).Soluble)
  (v : Seven.Tower.RationalSites.Place),
  s.SplitAt v →
    Nonempty
      (Seven.Tower.Pairing.SplitCups (T.application s hx hy).brauer s v
        ((T.application s hx hy).localClass v))
```

### [Seven.Tower.NormReview.fieldRestrict_representative](../formal/Tower/NormReviewSha.lean)

```lean
∀ (D : Seven.Tower.Primes.Data) (n : ℕ) (avoid : ¬D.good 85121)
  (abs : Seven.Tower.Compare.RationalCompletions) (E : Seven.Tower.Jacobian.Proper D n)
  (z : ↥((Seven.Tower.NormReview.fieldPresentation (Seven.Tower.NormReview.subfield E)).coeff 1).cycles),
  ∃ w,
    (∀ (g : ↥(D.K n).fixingSubgroup) (t : ↥(Seven.Tower.NormReview.subfield E).fixingSubgroup),
        ↑g = ↑t → ↑w g = ↑z t) ∧
      (Seven.Tower.NormReview.fieldRestrict D n avoid abs E)
          (((Seven.Tower.NormReview.fieldPresentation (Seven.Tower.NormReview.subfield E)).coeff 1).cls
            z) =
        ((Seven.Tower.NormReview.fieldPresentation (D.K n)).coeff 1).cls w
```

### [Seven.Tower.NormReview.subfield_bound](../formal/Tower/NormReviewBound.lean)

```lean
∀ {N : IntermediateField ℚ Seven.Tower.Primes.Data.L} [inst : FiniteDimensional ℚ ↥N]
  [inst_1 : IsGalois ℚ ↥N] {B : Seven.Tower.SignAction.FieldInputs N}
  {F : Seven.Tower.Uniform.PrimeFamily B} {m : ℕ},
  Seven.Tower.Compare.RationalCompletions →
    ∀ (A : Seven.Tower.Curves.Rational F m),
      Seven.Tower.Curves.Quadratic F.D m →
        ∀ (E : Seven.Tower.Jacobian.Proper F.D (m + 2))
          (x : Seven.Tower.NormReview.FieldSha (Seven.Tower.NormReview.subfield E)), 2 ^ (m + 3) • x = 0
```

### [Seven.Tower.NormReview.fieldOld_bound](../formal/Tower/NormReviewBound.lean)

```lean
∀ {N : IntermediateField ℚ Seven.Tower.Primes.Data.L} [inst : FiniteDimensional ℚ ↥N]
  [inst_1 : IsGalois ℚ ↥N] {B : Seven.Tower.SignAction.FieldInputs N}
  {F : Seven.Tower.Uniform.PrimeFamily B} {m : ℕ} (abs : Seven.Tower.Compare.RationalCompletions)
  (A : Seven.Tower.Curves.Rational F m),
  Seven.Tower.Curves.Quadratic F.D m →
    ∀ x ∈ Seven.Tower.NormReview.fieldOld F.D (m + 2) ⋯ abs, 2 ^ (m + 3) • x = 0
```

### [Seven.Tower.highest_two_cyclic_factors](../formal/Tower/HighestFactors.lean)

```lean
∀ {A : Type u_1} [inst : AddCommGroup A] [Finite A] (m : ℕ),
  (∀ (a : A), 2 ^ (m + 4) • a = 0) →
    ∀ (hR : ↥(nsmulAddMonoidHom (2 ^ (m + 3))).range ≃+ ZMod 2 × ZMod 2),
      ∃ H,
        (∀ (h : ↥H), 2 ^ (m + 3) • h = 0) ∧
          Nonempty (A ≃+ (ZMod (2 ^ (m + 4)) × ZMod (2 ^ (m + 4))) × ↥H)
```

### [Seven.Tower.Curves.allFields](../formal/Tower/FieldTheorem.lean)

```lean
∀ {B : Seven.Tower.FixedField.Built} {F : Seven.Tower.Uniform.FullPrimeFamily B}
  (abs : Seven.Tower.Compare.RationalCompletions) (A : Seven.Tower.Curves.Ground F),
  (∀ (m : ℕ), Seven.Tower.Curves.Quadratic (Seven.Tower.Curves.data F) m) →
    ∀ (H : Seven.Tower.Curves.Heights A), Seven.Tower.Curves.FieldStatement abs
```

### [Seven.Tower.Curves.atAllHeights](../formal/Tower/CurveChecks.lean)

```lean
∀ {V : Seven.Tower.Isogeny.Concrete} {Kum : Seven.Tower.Isogeny.KummerTheorem}
  {C : Seven.Tower.Curves.Charts V Kum} {B : Seven.Tower.FixedField.Built}
  {F : Seven.Tower.Uniform.FullPrimeFamily B},
  Seven.Tower.Compare.RationalCompletions →
    Seven.Tower.Compare.RelativeCompletions →
      ∀ (G : Seven.Tower.Curves.Geometry F.family.D) (L : Seven.Tower.Curves.LocalRules F.family.D)
        (R : Seven.Tower.Curves.GroundRules C F) (H : Seven.Tower.Curves.Heights R.ground),
        Seven.Tower.Curves.Statement
```

### [Seven.Tower.Curves.four](../formal/Tower/FieldCharts.lean)

```lean
∀ {V : Seven.Tower.Isogeny.Concrete} {Kum : Seven.Tower.Isogeny.KummerTheorem}
  (C : Seven.Tower.Curves.Charts V Kum) (I : Seven.Tower.Signed.Involutions),
  Seven.Tower.Curves.AuxEvaluation I →
    Seven.Tower.Curves.AP C I → ∀ (s : Seven.Tower.Pairing.PairSeed), C.MarkedPair s
```

### [Seven.Tower.Curves.fromLaws](../formal/Tower/FieldLaws.lean)

```lean
∀ {Kum : Seven.Tower.Isogeny.KummerTheorem} {B : Seven.Tower.FixedField.Built}
  (F : Seven.Tower.Uniform.FullPrimeFamily B)
  (S : Seven.Tower.Curves.StepLaws (Seven.Tower.Curves.data F))
  (Z : Seven.Tower.Curves.RealizationData Kum),
  Seven.Tower.Uniform.CompletionArithmetic →
    ∀ (abs : Seven.Tower.Compare.RationalCompletions),
      Seven.Tower.Compare.RelativeCompletions →
        ∀ (e : Seven.Tower.Curves.Extension Z.V Kum (Seven.Tower.Curves.data F) ⋯ S),
          (∀ (s : Seven.Tower.Pairing.PairSeed) (hx : (Seven.Tower.Signed.eigen s false).Soluble)
              (hy : (Seven.Tower.Signed.eigen s true).Soluble),
              Seven.Tower.Pairing.GoodRows (Z.ct.application s hx hy)) →
            (∀ (s : Seven.Tower.Pairing.PairSeed), Z.charts.MarkedPair s) ∧
              Seven.Tower.Curves.FieldStatement abs
```

### [Seven.Tower.Curves.natural_from_component](../formal/Tower/FieldRestriction.lean)

```lean
∀ (V : Seven.Tower.Isogeny.Concrete) (D : Seven.Tower.Primes.Data) (m : ℕ)
  (Kum : Seven.Tower.Isogeny.KummerTheorem) (avoid : ¬D.good 85121)
  (q : Seven.Tower.NormReview.TopCoordinate D m),
  Seven.Tower.Curves.ReadAtZero V D m q →
    ∀ (a : Seven.Characters.Cube (m + 2)) (d : ℚ) (hd : d ≠ 0) (eq : d = D.twist a)
      (x : Seven.Tower.Ambient.H (Seven.Tower.Ambient.left d)),
      q ((Seven.Tower.Ambient.raiseH avoid eq) x) =
        Additive.ofMul
          ((Seven.Descent.Global.sqMap (D.embed (m + 2) Seven.Tower.Primes.Data.originalEmbedding))
            (Additive.toMul ((Seven.Tower.Isogeny.Realization.leftChart V Kum d hd).squareclasses x)))
```

### [Seven.Tower.Isogeny.anchoredConcrete](../formal/Tower/WeilAnchor.lean)

```lean
Seven.Tower.Isogeny.BranchRichelotTheorem →
  Seven.Tower.Isogeny.BranchWeilTheorem → Nonempty { V // Seven.Tower.Isogeny.Anchored V }
```

### [Seven.Tower.Isogeny.Anchored.unique](../formal/Tower/WeilAnchor.lean)

```lean
∀ {V W : Seven.Tower.Isogeny.Concrete},
  Seven.Tower.Isogeny.Anchored V → Seven.Tower.Isogeny.Anchored W → V.left = W.left ∧ V.right = W.right
```

### [Seven.Tower.Pairing.Comparison.outside](../formal/Tower/PairingOutsideApplication.lean)

```lean
∀ {V : Seven.Tower.Isogeny.Concrete} {Kum : Seven.Tower.Isogeny.KummerTheorem}
  {C : Seven.Tower.Curves.Charts V Kum} {I : Seven.Tower.Signed.Involutions}
  (T : Seven.Tower.Pairing.Comparison C I) (AP : Seven.Tower.Pairing.CanonicalGoodAP T.P)
  (s : Seven.Tower.Pairing.PairSeed) (hx : (Seven.Tower.Signed.eigen s false).Soluble)
  (hy : (Seven.Tower.Signed.eigen s true).Soluble), Seven.Tower.Pairing.GoodRows (T.application s hx hy)
```

### [Seven.Tower.Curves.marked_and_tower](../formal/Tower/End.lean)

```lean
∀ {Kum : Seven.Tower.Isogeny.KummerTheorem} (Z : Seven.Tower.Curves.RationalModels Kum)
  {B : Seven.Tower.FixedField.Built} (F : Seven.Tower.Uniform.FullPrimeFamily B)
  (A : Seven.Tower.Uniform.CompletionArithmetic) (abs : Seven.Tower.Compare.RationalCompletions),
  Seven.Tower.Compare.RelativeCompletions →
    ∀ (Q : Seven.Tower.Norm.QuarticLocal.KummerTheory),
      Seven.Tower.Curves.FieldLaws A Q →
        (∀ (s : Seven.Tower.Pairing.PairSeed), Z.charts.MarkedPair s) ∧
          Seven.Tower.Curves.FieldStatement abs
```

### [Seven.Tower.Curves.rational_models](../formal/Tower/End.lean)

```lean
∀ {Kum : Seven.Tower.Isogeny.KummerTheorem},
  Seven.Tower.Isogeny.BranchWeilTheorem →
    Seven.Tower.Curves.PolarizedModels Kum → Nonempty (Seven.Tower.Curves.RationalModels Kum)
```

### [Seven.Tower.Curves.rankZeroTower](../formal/Tower/End.lean)

```lean
Seven.Tower.FixedField.RamificationRules →
  Seven.Tower.FixedField.NarrowRayExistence →
    ∀ (hilbert : Seven.Tower.FixedField.HilbertSymbols),
      Seven.Tower.SignAction.Chebotarev →
        ∀ (Kum : Seven.Tower.Isogeny.KummerTheorem),
          Seven.Tower.Isogeny.BranchWeilTheorem →
            Seven.Tower.Curves.PolarizedModels Kum →
              ∀ (A : Seven.Tower.Uniform.CompletionArithmetic)
                (abs : Seven.Tower.Compare.RationalCompletions),
                Seven.Tower.Compare.RelativeCompletions →
                  ∀ (Q : Seven.Tower.Norm.QuarticLocal.KummerTheory),
                    Seven.Tower.Curves.FieldLaws A Q → Seven.Tower.Curves.FieldStatement abs
```

### [Seven.Tower.Pairing.Comparison.outside_localClass_zero](../formal/Tower/PairingOutsideApplication.lean)

```lean
∀ {V : Seven.Tower.Isogeny.Concrete} {Kum : Seven.Tower.Isogeny.KummerTheorem}
  {C : Seven.Tower.Curves.Charts V Kum} {I : Seven.Tower.Signed.Involutions}
  (T : Seven.Tower.Pairing.Comparison C I) (AP : Seven.Tower.Pairing.CanonicalGoodAP T.P)
  (s : Seven.Tower.Pairing.PairSeed) (hx : (Seven.Tower.Signed.eigen s false).Soluble)
  (hy : (Seven.Tower.Signed.eigen s true).Soluble) {p : ℕ} [inst : Fact (Nat.Prime p)],
  ¬p ∣ s.supportProduct → (T.application s hx hy).localClass (Seven.Tower.Pairing.GoodPlace p) = 0
```

### [Seven.Tower.Curves.MatchAt.index](../formal/Tower/FieldLocalPoints.lean)

```lean
∀ {V : Seven.Tower.Isogeny.Concrete} {Kum : Seven.Tower.Isogeny.KummerTheorem}
  {C : Seven.Tower.Curves.Charts V Kum} {v : Seven.Descent.Global.RecordedPlace} {t : ℤ} {nt : t ≠ 0}
  {A : Type} [inst : AddCommGroup A] {k : A →+ Seven.Tower.Norm.Squareclasses Seven.Descent.Side.J ↑↑v}
  (h : Seven.Tower.Curves.MatchAt C v t nt k),
  (Seven.Tower.Norm.twice A).range.index = 2 ^ Seven.Descent.Global.dimension Seven.Descent.Side.J ↑↑v
```

### [Seven.Tower.Curves.MatchAt.kernel](../formal/Tower/FieldLocalPoints.lean)

```lean
∀ {V : Seven.Tower.Isogeny.Concrete} {Kum : Seven.Tower.Isogeny.KummerTheorem}
  {C : Seven.Tower.Curves.Charts V Kum} {v : Seven.Descent.Global.RecordedPlace} {t : ℤ} {nt : t ≠ 0}
  {A : Type} [inst : AddCommGroup A] {k : A →+ Seven.Tower.Norm.Squareclasses Seven.Descent.Side.J ↑↑v}
  (h : Seven.Tower.Curves.MatchAt C v t nt k), k.ker = (Seven.Tower.Norm.twice A).range
```

### [Seven.Tower.Curves.GoodUnits.toInert](../formal/Tower/FieldUnit.lean)

```lean
∀ {V : Seven.Tower.Isogeny.Concrete} {Kum : Seven.Tower.Isogeny.KummerTheorem}
  {C : Seven.Tower.Curves.Charts V Kum},
  Seven.Tower.Curves.GoodUnits C → Seven.Tower.Curves.UnitAtInert C
```

### [Seven.Tower.Norm.QuarticLocal.valuation_root](../formal/Tower/QuarticLocalArithmetic.lean)

```lean
∀ {p : ℕ} (h : Prime ↑p),
  ¬p ∣ 2 * 3 * 11 * 71 →
    Seven.Tower.Norm.QuarticLocal.valuation h (Seven.Tower.Norm.QuarticLocal.root h) = 0
```

### [Seven.Tower.Norm.QuarticLocal.scaled_irreducible](../formal/Tower/QuarticLocalFactor.lean)

```lean
∀ {p : ℕ} [inst : Fact (Nat.Prime p)] (h : Prime ↑p)
  (T : Seven.Tower.Uniform.CompletionTensor p ⇑(Seven.Tower.Norm.QuarticLocal.factor h).place.embed)
  (d : ℤ),
  d ≠ 0 →
    Irreducible (Seven.Descent.Global.monicQuartic Seven.Descent.Side.J (Polynomial.C ↑d) Polynomial.X)
```

### [Seven.Tower.Norm.QuarticLocal.unitSquare](../formal/Tower/QuarticLocalArithmetic.lean)

```lean
∀ {p : ℕ} (h : Prime ↑p) [Fact (Nat.Prime p)], p ≠ 2 → ∀ (u : ℤ), ¬↑p ∣ u → IsSquare ↑u
```

### [Seven.Tower.Norm.LocalPointFormulas.witness](../formal/Tower/NormCheckedEvaluation.lean)

```lean
∀ {A : Type} [inst : AddCommGroup A] {a : Seven.Descent.Side} {p : ℕ}
  {k : A →+ Seven.Tower.Norm.Squareclasses a p} {d : ℤ},
  Seven.Tower.Norm.LocalPointFormulas k d →
    d ≠ 0 →
      ∀ (w : Seven.Descent.Witness) (hp : p = 0 ∨ Nat.Prime p),
        Seven.Descent.Witness.Point a d p hp w →
          Seven.Descent.Global.Witness.avoidsZero w →
            Seven.Descent.Witness.squareclassRepresentative d (Seven.Descent.Global.theta a) w ≠ 0 →
              Seven.Descent.Witness.check a d p w = true →
                Seven.Tower.Norm.QuarticImage k
                  (Seven.Descent.Witness.squareclassRepresentative d (Seven.Descent.Global.theta a) w)
```

### [Seven.Tower.Curves.rankZeroTower_explicit](../formal/Tower/End.lean)

```lean
Seven.Tower.FixedField.RamificationRules →
  Seven.Tower.FixedField.NarrowRayExistence →
    ∀ (hilbert : Seven.Tower.FixedField.HilbertSymbols),
      Seven.Tower.SignAction.Chebotarev →
        ∀ (Kum : Seven.Tower.Isogeny.KummerTheorem),
          Seven.Tower.Isogeny.BranchWeilTheorem →
            Seven.Tower.Curves.PolarizedModels Kum →
              ∀ (A : Seven.Tower.Uniform.CompletionArithmetic)
                (abs : Seven.Tower.Compare.RationalCompletions),
                Seven.Tower.Compare.RelativeCompletions →
                  ∀ (Q : Seven.Tower.Norm.QuarticLocal.KummerTheory),
                    Seven.Tower.Curves.FieldLaws A Q →
                      ∃ D,
                        StrictMono D.seq ∧
                          (∀ (i : ℕ), Nat.Prime (D.seq i)) ∧
                            D.P 0 = 797 ∧
                              D.Q 0 = 1181 ∧
                                ∃ (avoid : ¬D.good 85121),
                                  ∀ (n : ℕ),
                                    2 ≤ n →
                                      let T := Seven.Tower.NormReview.FieldSha (D.K n);
                                      Module.finrank ℚ ↥(D.K n) = 2 ^ n ∧
                                        Module.rank ℤ ↥(Seven.Tower.Jacobian.rationalOver (D.K n)) = 0 ∧
                                          Nat.card T = 2 ^ ((8 * n - 6) * 2 ^ (n - 2) + 8) ∧
                                            (∀ (t : T), 2 ^ (n + 2) • t = 0) ∧
                                              Nonempty
                                                  (↥(nsmulAddMonoidHom (2 ^ (n + 1))).range ≃+
                                                    Seven.Tower.Height.Bit × Seven.Tower.Height.Bit) ∧
                                                (∃ H,
                                                    (∀ (h : ↥H), 2 ^ (n + 1) • h = 0) ∧
                                                      Nonempty
                                                        (T ≃+
                                                          (ZMod (2 ^ (n + 2)) × ZMod (2 ^ (n + 2))) ×
                                                            ↥H)) ∧
                                                  (∀ x ∈ Seven.Tower.NormReview.fieldOld D n avoid abs,
                                                      2 ^ (n + 1) • x = 0) ∧
                                                    ∃ t,
                                                      addOrderOf t = 2 ^ (n + 2) ∧
                                                        t ∉ Seven.Tower.NormReview.fieldOld D n avoid abs
```
