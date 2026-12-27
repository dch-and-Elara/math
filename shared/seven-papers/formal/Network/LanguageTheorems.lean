import Network.LanguageSyntax

namespace Network.Language
open Set Filter MeasureTheory
open scoped _root_.Topology
noncomputable section

variable {s n m : ℕ} {G : Topology s n} {L : SourceLayout G}
  {d : Fin s → ℕ} {b : Fin n → ℕ} {D : FormatDefinability}
  {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {A : Type}


variable {S : Signature}

theorem program_uniform_grid (M : Interprets S D) (C : Cells D G L d b) (density : Density D (Space G L d b))
    (f : Block m → Analog G d b) (hf : Program S L f) (hn : Infeasible G d b)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ (A : Finset ℝ), B ≤ A.card → ∀ θ : Block m,
      ∀ enc : ∀ i, Block (d i) → WireBlock G L d b i,
        (Measure.pi (formatGridLaw G L A enc)).real (formatRelation G L (f θ)) < ε :=
  uniform_grid C density f (fixed M hf) hn ε he

theorem program_polynomial_grid (M : Interprets orderedField D) (C : Cells D G L d b)
    (reg : Regularity D (Space G L d b)) (qe : Elimination D G L d b)
    (f : Block m → Analog G d b) (hf : Program orderedField L f) (hn : Infeasible G d b) :
    ∃ H γ : ℝ, 0 < H ∧ 0 < γ ∧ ∀ (A : Finset ℝ), A.Nonempty → ∀ θ : Block m,
      ∀ enc : ∀ i, Block (d i) → WireBlock G L d b i,
        (Measure.pi (formatGridLaw G L A enc)).real (formatRelation G L (f θ)) ≤
          H * (A.card : ℝ)^(-γ) :=
  polynomial_grid C reg qe f (fixed M hf) hn

theorem program_error_floor (M : Interprets S D) (C : Cells D G L d b) (coh : Consistent C) (U : Boxes D G d b)
    (embed : X → Tuples G L d b) (hem : Continuous embed)
    (ρ : (i : Fin s) → ProbabilityMeasure (Block (d i)))
    (rich : ∀ i E, (C.dim i).productDef id E → (C.dim i).productDim id E < d i →
      (ρ i).toMeasure Eᶜ ≠ 0)
    (μ : A → ProbabilityMeasure X) (prod : ∀ a, Independent embed ρ (μ a))
    (f : Block m → Analog G d b) (hf : Program S L f) (θ : A → Block m)
    (ok : ∀ a, Good U L (f (θ a)))
    (inside : ∀ a x v, atPort G L (f (θ a)) (embed x) v ∈ U.A v)
    (hn : Infeasible G d b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, ε ≤ ∫ x, formatGraphLoss G L (f (θ a)) (embed x) ∂(μ a : Measure X) :=
  error_floor C coh U embed hem ρ rich μ prod f (fixed M hf) θ ok inside hn

theorem program_ae (M : Interprets S D) (C : Cells D G L d b)
    (coh : Consistent C) (f : Analog G d b) (hf : Program S L (fun _ : Block 0 => f))
    (μ : (i : Fin s) → Measure (Block (d i))) [∀ i, IsProbabilityMeasure (μ i)]
    (enc : ∀ i, Block (d i) → WireBlock G L d b i)
    (hm : ∀ i, Measurable (enc i))
    (rich : ∀ i E, (C.dim i).productDef id E → (C.dim i).productDim id E < d i → μ i Eᶜ ≠ 0)
    (hex : ∀ᵐ x ∂Measure.pi μ, ∀ v i (h : G.demand v = some i),
      run G (formatSeparate G L f enc) x v = wanted G h x) :
    ∃ g : Linear G d b, Exact G univ (fun v => g v) := by
  apply format_tame_ae_borel G L f C.cell (C.geometry _ (fixed M hf) 0) μ enc hm _ hex
  intro i E h
  obtain ⟨hd,hr⟩ := coh f (fixed M hf) i E h
  exact rich i E hd hr

end
#print axioms program_uniform_grid
#print axioms program_polynomial_grid
#print axioms program_error_floor
#print axioms program_ae
end Network.Language
