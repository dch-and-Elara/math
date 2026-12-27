import Network.DiscreteRates
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace Network

open scoped ENNReal _root_.Topology
open Filter Set MeasureTheory

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- The law of independent scalar samples in every coordinate, including across
    distinct source groups. -/
noncomputable def iidSource (μ : Measure ℝ) (d : Fin s → ℕ) : Measure (Source d) :=
  Measure.pi fun i => Measure.pi (fun _ : Fin (d i) => μ)

instance iidSource_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidSource μ d) := by
  unfold iidSource
  infer_instance

theorem ae_supported_iid {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : Set ℝ}
    (hK : MeasurableSet K) (hμ : μ Kᶜ = 0) :
    ∀ᵐ x ∂iidSource μ d, Supported K x := by
  have he : {x : Source d | Supported K x} =
      Set.pi Set.univ (fun i : Fin s => Set.pi Set.univ (fun _ : Fin (d i) => K)) := by
    ext x
    simp [Supported, Set.mem_pi]
  have hmass : μ K = 1 := (prob_compl_eq_zero_iff hK).mp hμ
  change {x : Source d | Supported K x} ∈ ae (iidSource μ d)
  rw [he, mem_ae_iff_prob_eq_one (MeasurableSet.univ_pi fun i =>
    MeasurableSet.univ_pi fun _ : Fin (d i) => hK), iidSource, Measure.pi_pi]
  simp only [Measure.pi_pi, hmass, Finset.prod_const_one]

abbrev DemandGate := {v : Fin n // (G.demand v).isSome}

def demandGroup (v : DemandGate G) : Fin s := (G.demand v).get v.property

theorem demandGroup_spec (v : DemandGate G) :
    G.demand v = some (demandGroup G v) := (Option.some_get v.property).symm

/-- The squared Euclidean errors of all demands, divided by total source dimension.
    Multiple terminal demands for the same group are counted individually. -/
noncomputable def normalizedSquareError (f : Analog G d b) (x : Source d) : ℝ≥0∞ :=
  (↑(∑ i, d i) : ℝ≥0∞)⁻¹ *
    ∑ v : DemandGate G, ∑ k : Fin (outputDim G d b v),
      ENNReal.ofReal ((run G f x v k - wanted G (demandGroup_spec G v) x k)^2)

noncomputable def normalizedMSE (μ : Measure ℝ) (f : Analog G d b) : ℝ≥0∞ :=
  ∫⁻ x, normalizedSquareError G f x ∂iidSource μ d

theorem normalizedMSE_exact {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : Set ℝ}
    (hK : MeasurableSet K) (hμ : μ Kᶜ = 0) (f : Analog G d b) (hf : Exact G K f) :
    normalizedMSE G μ f = 0 := by
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_supported_iid (d := d) hK hμ] with x hx
  have hzero : ∀ v : DemandGate G, run G f x v = wanted G (demandGroup_spec G v) x :=
    fun v => hf x hx v (demandGroup G v) (demandGroup_spec G v)
  simp [normalizedSquareError, hzero]

/-- Fix each local gain along the entire growing-block sequence, then close the
    achievable set. A different sequence in the outer closure can use other gains. -/
def RobustLimits (μ : Measure ℝ) : Set (Rate G) :=
  {u | ∃ (d : ℕ → Fin s → ℕ) (b : ℕ → Fin n → ℕ) (N : ℕ → ℝ)
      (L : Fin n → NNReal) (f : ∀ j, Analog G (d j) (b j)),
    (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
    (∀ j, Gains G L (f j)) ∧ Tendsto (fun j => normalizedMSE G μ (f j)) atTop (𝓝 0) ∧
    Tendsto (fun j => normalized G (d j) (b j) (N j)) atTop (𝓝 u)}

def RobustRegion (μ : Measure ℝ) : Set (Rate G) := closure (RobustLimits G μ)

theorem exactRegion_subset_robustRegion {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : Set ℝ}
    (hK : MeasurableSet K) (hμ : μ Kᶜ = 0) :
    ExactRegion G K ⊆ RobustRegion G μ := by
  apply closure_mono
  rintro u ⟨d,b,N,L,hN,hInf,hf,hrate⟩
  choose f hf hg using hf
  exact ⟨d,b,N,L,f,hN,hInf,hg, by
    simp only [normalizedMSE_exact G hK hμ _ (hf _), tendsto_const_nhds], hrate⟩

abbrev BinarySources (d : Fin s → ℕ) := (i : Fin s) → Digits 2 (d i)

def BinarySuccess (f : Discrete G d b 2 2) (x : BinarySources d) : Prop :=
  ∀ v : DemandGate G, run G f x v = discreteWanted G (demandGroup_spec G v) x

/-- Uniform independent binary messages give counting probability on the full
    product. Block error is the event that at least one demand fails. -/
noncomputable def binaryBlockError (f : Discrete G d b 2 2) : ℝ :=
  open Classical in
  ((Finset.univ.filter fun x : BinarySources d => ¬BinarySuccess G f x).card : ℝ) /
    Fintype.card (BinarySources d)

theorem binaryBlockError_exact (f : Discrete G d b 2 2) (hf : ZeroError G f) :
    binaryBlockError G f = 0 := by
  classical
  have h : (Finset.univ.filter fun x : BinarySources d => ¬BinarySuccess G f x) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun x _ hn => hn fun v =>
      hf x v (demandGroup G v) (demandGroup_spec G v)
  simp [binaryBlockError, h]

def DiscreteVanishingLimits : Set (Rate G) :=
  {u | ∃ (d : ℕ → Fin s → ℕ) (b : ℕ → Fin n → ℕ) (N : ℕ → ℝ)
      (f : ∀ j, Discrete G (d j) (b j) 2 2),
    (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
    Tendsto (fun j => binaryBlockError G (f j)) atTop (𝓝 0) ∧
    Tendsto (fun j => normalized G (d j) (b j) (N j)) atTop (𝓝 u)}

def DiscreteVanishingRegion : Set (Rate G) := closure (DiscreteVanishingLimits G)

theorem discreteRegion_subset_vanishing : DiscreteRegion G ⊆ DiscreteVanishingRegion G := by
  rw [discrete_region_eq_closure_limits]
  apply closure_mono
  rintro u ⟨d,b,N,hN,hInf,hf,hrate⟩
  choose f hf using hf
  exact ⟨d,b,N,f,hN,hInf, by
    simp only [binaryBlockError_exact G _ (hf _), tendsto_const_nhds], hrate⟩

#print axioms Network.exactRegion_subset_robustRegion
#print axioms Network.discreteRegion_subset_vanishing

end Network
