import Network.LanguageBoxes
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

namespace Network.Language
open Set Filter MeasureTheory
open scoped _root_.Topology
noncomputable section

variable {s n : ℕ} {G : Topology s n} {L : SourceLayout G}
  {d : Fin s → ℕ} {b : Fin n → ℕ}
  {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (embed : X → Tuples G L d b) (ρ : (i : Fin s) → ProbabilityMeasure (Block (d i)))

def marginal (μ : ProbabilityMeasure X) (i : Fin s) : ProbabilityMeasure (Space G L d b i) :=
  μ.map (fun x => embed x i)

def Independent (μ : ProbabilityMeasure X) : Prop :=
  μ.map embed = ProbabilityMeasure.pi (marginal embed μ) ∧
  ∀ i, (marginal embed μ i).map Prod.fst = ρ i

omit [CompactSpace X] in
theorem independent_limit (hem : Continuous embed) {μ : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} (h : Tendsto μ atTop (𝓝 ν))
    (a : ∀ j, Independent embed ρ (μ j)) : Independent embed ρ ν := by
  have hi (i : Fin s) : Tendsto (fun j => marginal embed (μ j) i) atTop (𝓝 (marginal embed ν i)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν h ((continuous_apply i).comp hem)
  constructor
  · have hp := ProbabilityMeasure.continuous_pi.tendsto (marginal embed ν)
    have joint : Tendsto (fun j => marginal embed (μ j)) atTop (𝓝 (marginal embed ν)) :=
      tendsto_pi_nhds.mpr hi
    have ht := hp.comp joint
    exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν h hem)
      (ht.congr' (Eventually.of_forall fun j => (a j).1.symm))
  · intro i
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hi i) continuous_fst
    exact tendsto_nhds_unique hm
      (tendsto_const_nhds.congr' (Eventually.of_forall fun j => ((a j).2 i).symm))

theorem compact_laws (hem : Continuous embed) (μ : ℕ → ProbabilityMeasure X)
    (a : ∀ j, Independent embed ρ (μ j)) :
    ∃ (k : ℕ → ℕ) (ν : ProbabilityMeasure X), StrictMono k ∧
      Tendsto (μ ∘ k) atTop (𝓝 ν) ∧ Independent embed ρ ν := by
  obtain ⟨ν,k,hk,ht⟩ := CompactSpace.tendsto_subseq μ
  exact ⟨k,ν,hk,ht,independent_limit embed ρ hem ht (fun j => a (k j))⟩

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
lemma independent_measure {μ : ProbabilityMeasure X}
    (a : Independent embed ρ μ) :
    (μ : Measure X).map embed = Measure.pi (fun i => (marginal embed μ i).toMeasure) ∧
    ∀ i, (marginal embed μ i).toMeasure.map Prod.fst = (ρ i).toMeasure := by
  constructor
  · exact congrArg ProbabilityMeasure.toMeasure a.1
  · exact fun i => congrArg ProbabilityMeasure.toMeasure (a.2 i)

end
#print axioms compact_laws
#print axioms independent_measure
end Network.Language
