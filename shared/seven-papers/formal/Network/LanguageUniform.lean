import Network.LanguageDistal

namespace Network.Language
open Set MeasureTheory
noncomputable section

variable {s n m : ℕ} {G : Topology s n} {L : SourceLayout G}
  {d : Fin s → ℕ} {b : Fin n → ℕ} {D : FormatDefinability}

def Infeasible (G : Topology s n) (d : Fin s → ℕ) (b : Fin n → ℕ) : Prop :=
  ¬ ∃ g : Linear G d b, Exact G univ (fun v => g v)

/-- §5.1. One threshold for every parameter, every real grid of the
specified size or larger and all separate encoders, including encoders
without any measurability or regularity off the finite grid. -/
theorem uniform_grid (C : Cells D G L d b) (density : Density D (Space G L d b))
    (f : Block m → Analog G d b) (hf : Fixed G L D f) (hn : Infeasible G d b)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ (A : Finset ℝ), B ≤ A.card → ∀ θ : Block m,
      ∀ enc : ∀ i, Block (d i) → WireBlock G L d b i,
        (Measure.pi (formatGridLaw G L A enc)).real (formatRelation G L (f θ)) < ε := by
  obtain ⟨δ,hδ,r,E,formula,dense⟩ := density m (fun θ => formatRelation G L (f θ))
    (joint_relation G L D f hf) (ε/2) (half_pos he)
  choose N hN using fun i => C.bound i (formula i)
  obtain ⟨B,hB⟩ := threshold d N δ hδ
  refine ⟨B+1,fun A hA θ enc => ?_⟩
  have h₀ : A.Nonempty := Finset.card_pos.mp (by omega)
  by_contra! h
  obtain ⟨u,sub,mass⟩ := dense θ (formatGraphGrid G L A enc) (finite_graph G L h₀ enc)
    ((half_lt_self he).trans_le h)
  have hs (i : Fin s) : (interior (Prod.fst '' E i (u i))).Nonempty := by
    by_contra! hempty
    exact (hB A.card (by omega) i).not_ge ((mass i).trans
      (small_graph_mass G L A h₀ enc i _ (hN i (u i) hempty)))
  choose g hg hsect using fun i => C.choice i (C.specialize i (formula i) (u i)) f hf θ (hs i)
  exact hn (format_rectangle_linear G L (f θ) _ sub g
    (fun i => interior (Prod.fst '' E i (u i))) (fun _ => isOpen_interior) hs hsect
    ((C.geometry f hf θ).regular g hg))

end
#print axioms uniform_grid
end Network.Language
