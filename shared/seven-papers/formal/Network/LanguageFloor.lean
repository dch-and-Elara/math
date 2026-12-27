import Network.LanguageLoss
import Network.LanguageLaws
import Network.LanguageUniform

namespace Network.Language
open Set Filter MeasureTheory
open scoped _root_.Topology
noncomputable section

variable {s n m : ℕ} {G : Topology s n} {L : SourceLayout G}
  {d : Fin s → ℕ} {b : Fin n → ℕ} {D : FormatDefinability}
  {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {A : Type}

/-- Coordinate agreement of dimension predicates for local sections and
for the raw definable sets in a given o-minimal structure. -/
def Consistent (C : Cells D G L d b) : Prop :=
  ∀ (f : Analog G d b) (h : Fixed G L D (fun _ : Block 0 => f)) i E,
    (C.geometry _ h 0).rawSmall i E → (C.dim i).productDef id E ∧ (C.dim i).productDim id E < d i

/-- §6.2. The raw laws are fixed and the graph laws are independent.
The family may use arbitrary separately encoded wires, with no gain at
the source. Only reached port tuples are required in the compact boxes. -/
theorem error_floor (C : Cells D G L d b) (coh : Consistent C) (U : Boxes D G d b)
    (embed : X → Tuples G L d b) (hem : Continuous embed)
    (ρ : (i : Fin s) → ProbabilityMeasure (Block (d i)))
    (rich : ∀ i E, (C.dim i).productDef id E → (C.dim i).productDim id E < d i →
      (ρ i).toMeasure Eᶜ ≠ 0)
    (μ : A → ProbabilityMeasure X) (prod : ∀ a, Independent embed ρ (μ a))
    (f : Block m → Analog G d b) (hf : Fixed G L D f) (θ : A → Block m)
    (ok : ∀ a, Good U L (f (θ a)))
    (inside : ∀ a x v, atPort G L (f (θ a)) (embed x) v ∈ U.A v)
    (hn : Infeasible G d b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, ε ≤ ∫ x, formatGraphLoss G L (f (θ a)) (embed x) ∂(μ a : Measure X) := by
  refine format_fixed_family_error_floor G L (fun a => f (θ a)) μ embed hem.measurable C.cell
    (fun a => continuous_loss hem (fun v h => (ok a v h).1) (inside a)) ?_ hn
  intro a
  obtain ⟨k,g,hk,dg,good,lim⟩ := subsequence U f hf (θ ∘ a) (fun j => ok (a j))
  obtain ⟨j,ν,hj,t,ind⟩ := compact_laws embed ρ hem (fun i => μ (a (k i))) (fun i => prod _)
  obtain ⟨hν,hρ⟩ := independent_measure embed ρ ind
  have h : Fixed G L D (fun _ : Block 0 => g) := fun v hv => D.comp D.snd (dg v hv)
  let P := C.geometry _ h 0
  refine ⟨k ∘ j,g,ν,P,(fun i => (marginal embed ν i).toMeasure),
    (hk.comp hj).tendsto_atTop,t,fun i => (marginal embed ν i).property,hν,?_,?_⟩
  · intro i E hE
    rw [hρ i]
    exact rich i E (coh g h i E hE).1 (coh g h i E hE).2
  · exact loss_limit U hem (fun i => ok (a (k (j i)))) good (fun i => inside (a (k (j i))))
      (fun v hv V hV => hj.tendsto_atTop.eventually (lim v hv V hV))

end
#print axioms error_floor
end Network.Language
