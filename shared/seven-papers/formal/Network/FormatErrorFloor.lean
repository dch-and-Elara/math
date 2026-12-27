import Network.FormatBoxLimit

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}
  (L : SourceLayout G)

/-- Compactness supplies a subsequence for every sequence of realized
    downstream maps and graph laws in the fixed-format family. The
    positive loss floor then follows from the original network relation. -/
theorem format_fixed_family_error_floor {X A : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (F : A → Analog G d b) (μ : A → ProbabilityMeasure X)
    (embed : X → (i : Fin s) → FormatGraphSpace (d := d) (b := b) G L i) (hem : Measurable embed)
    (T : FormatCellTheory (FormatGraphSpace (d := d) (b := b) G L))
    (hc : ∀ a, Continuous (fun x => formatGraphLoss G L (F a) (embed x)))
    (hcompact : ∀ a : ℕ → A,
      ∃ (k : ℕ → ℕ) (f : Analog G d b) (ν : ProbabilityMeasure X) (P : FormatProjectionTheory G L f T)
        (νi : (i : Fin s) → Measure (FormatGraphSpace (d := d) (b := b) G L i)),
      Tendsto k atTop atTop ∧ Tendsto (fun j => μ (a (k j))) atTop (𝓝 ν) ∧
      (∀ i, IsProbabilityMeasure (νi i)) ∧ (ν : Measure X).map embed = Measure.pi νi ∧
      (∀ i U, P.rawSmall i U → (νi i).map Prod.fst Uᶜ ≠ 0) ∧
      Continuous (fun x => formatGraphLoss G L f (embed x)) ∧
      TendstoUniformly (fun j x => formatGraphLoss G L (F (a (k j))) (embed x))
        (fun x => formatGraphLoss G L f (embed x)) atTop)
    (hno : ¬ ∃ g : Linear G d b, Exact G univ (fun v => g v)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, ε ≤ ∫ x, formatGraphLoss G L (F a) (embed x) ∂(μ a : Measure X) := by
  by_contra! hn
  let ε (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  choose a ha using fun k => hn (ε k) (hε k)
  obtain ⟨k,f,ν,P,νi,hk,hν,hprob,hprod,hraw,hfc,hU⟩ := hcompact a
  have (i : Fin s) : IsProbabilityMeasure (νi i) := hprob i
  have hE : Tendsto (fun j => ∫ x, formatGraphLoss G L (F (a (k j))) (embed x) ∂(μ (a (k j)) : Measure X))
      atTop (𝓝 0) := by
    have hε' : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hε'.comp hk)
    · intro j
      exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact fun j => (ha (k j)).le
  exact hno (format_box_limit_feasible G L f (fun j => F (a (k j))) T P embed hem
    (fun j => μ (a (k j))) ν hν νi hprod hraw (fun j => hc (a (k j))) hfc hU hE)

#print axioms Network.format_fixed_family_error_floor

end Network
