import Network.AffineGrid
import Mathlib.MeasureTheory.Measure.NullMeasurable

namespace Network

open Set MeasureTheory
open scoped ENNReal

/-- The point-mass bound of a scalar marginal, including the value zero
    when every singleton is null. -/
noncomputable def traceMaxAtom (μ : Measure ℝ) : ℝ≥0∞ := ⨆ x : ℝ, μ {x}

@[simp] theorem traceMaxAtom_eq_zero (μ : Measure ℝ) [NullSingletonClass μ] :
    traceMaxAtom μ = 0 := by
  simp [traceMaxAtom]

/-- The actual law of independent, possibly different raw scalar marginals
    in the network's original source coordinates. -/
noncomputable def traceProductLaw {s : ℕ} {d : Fin s → ℕ} (μ : RawCoord d → Measure ℝ) :
    Measure (Source d) :=
  Measure.pi fun i => Measure.pi fun k : Fin (d i) => μ ⟨i,k⟩

instance traceProductLaw_probability {s : ℕ} {d : Fin s → ℕ} (μ : RawCoord d → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] : IsProbabilityMeasure (traceProductLaw μ) := by
  unfold traceProductLaw
  infer_instance

theorem traceProductLaw_iid {s : ℕ} (d : Fin s → ℕ) (μ : Measure ℝ) :
    traceProductLaw (fun _ : RawCoord d => μ) = iidSource μ d := rfl

theorem trace_curry_preserving {s : ℕ} {d : Fin s → ℕ} (μ : RawCoord d → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : Fin s) (_ : Fin (d i)) => ℝ))
      (Measure.pi μ) (traceProductLaw μ) := by
  let e := MeasurableEquiv.piCurry (fun (i : Fin s) (_ : Fin (d i)) => ℝ)
  have h : MeasurePreserving e.symm (traceProductLaw μ) (Measure.pi μ) := by
    refine ⟨e.symm.measurable,?_⟩
    symm
    apply Measure.pi_eq
    intro A hA
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hA)]
    have hp : e.symm ⁻¹' pi univ A = pi univ (fun i : Fin s => pi univ (fun k : Fin (d i) => A ⟨i,k⟩)) := by
      ext x
      simp only [mem_preimage,mem_pi,mem_univ,true_implies]
      exact ⟨fun h i k => h ⟨i,k⟩,fun h p => h p.1 p.2⟩
    rw [hp,traceProductLaw,Measure.pi_pi]
    simp only [Measure.pi_pi,Fintype.prod_sigma]
  exact h.symm

private theorem trace_section_mass {ι : Type} (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)]
    (q : ι) [Fintype {p : ι // p = q}] {D : Set ({p : ι // p = q} → ℝ)}
    (hD : D.Subsingleton) :
    (Measure.pi fun p : {p : ι // p = q} => μ p) D ≤ traceMaxAtom (μ q) := by
  by_cases h : D.Nonempty
  · obtain ⟨a,ha⟩ := h
    calc
      _ ≤ (Measure.pi fun p : {p : ι // p = q} => μ p) {a} :=
        measure_mono (fun b hb => mem_singleton_iff.mpr (hD hb ha))
      _ = μ q {a ⟨q,rfl⟩} := by
        rw [Measure.pi_singleton]
        refine Fintype.prod_eq_single (f := fun p : {p : ι // p = q} => μ p {a p})
          ⟨q,rfl⟩ (fun p hp => ?_)
        exact (hp (Subtype.ext p.property)).elim
      _ ≤ _ := le_iSup (fun x : ℝ => μ q {x}) _
  · rw [not_nonempty_iff_eq_empty.mp h,measure_empty]
    exact bot_le

private theorem trace_fiber_mass {ι : Type} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (q : ι) {S : Set (ι → ℝ)}
    (hS : MeasurableSet S)
    (huniq : ∀ x ∈ S, ∀ y ∈ S, (∀ p, p ≠ q → x p = y p) → x q = y q) :
    (Measure.pi μ) S ≤ traceMaxAtom (μ q) := by
  -- Use the same finite index instances as the measure-preserving split.
  let countChosen : Fintype {p : ι // p = q} := Subtype.fintype (fun p => p = q)
  let countRest : Fintype {p : ι // p ≠ q} := Subtype.fintype (fun p => p ≠ q)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun p => p = q)
  let T := e.symm ⁻¹' S
  let ν := Measure.pi fun p : {p : ι // p = q} => μ p
  let κ := Measure.pi fun p : {p : ι // p ≠ q} => μ p
  have hT : MeasurableSet T := e.symm.measurable hS
  have hpres : MeasurePreserving e (Measure.pi μ) (ν.prod κ) :=
    measurePreserving_piEquivPiSubtypeProd (α := fun _ : ι => ℝ) μ (fun p => p = q)
  have hpre : e ⁻¹' T = S := by
    ext x
    change e.symm (e x) ∈ S ↔ x ∈ S
    rw [MeasurableEquiv.symm_apply_apply]
  have hfiber (w : {p : ι // p ≠ q} → ℝ) : ν ((fun a => (a,w)) ⁻¹' T) ≤ traceMaxAtom (μ q) := by
    apply trace_section_mass μ q
    intro a ha b hb
    have he := huniq (e.symm (a,w)) ha (e.symm (b,w)) hb (fun p hp => by
      change (e (e.symm (a,w))).2 ⟨p,hp⟩ = (e (e.symm (b,w))).2 ⟨p,hp⟩
      simp only [MeasurableEquiv.apply_symm_apply])
    change (e (e.symm (a,w))).1 ⟨q,rfl⟩ = (e (e.symm (b,w))).1 ⟨q,rfl⟩ at he
    simp only [MeasurableEquiv.apply_symm_apply] at he
    funext p
    rw [show p = ⟨q,rfl⟩ from Subtype.ext p.property]
    exact he
  calc
    (Measure.pi μ) S = (Measure.pi μ) (e ⁻¹' T) := (congrArg (Measure.pi μ) hpre).symm
    _ = (ν.prod κ) T := hpres.measure_preimage hT.nullMeasurableSet
    _ = ∫⁻ w, ν ((fun a => (a,w)) ⁻¹' T) ∂κ := Measure.prod_apply_symm hT
    _ ≤ ∫⁻ _, traceMaxAtom (μ q) ∂κ := lintegral_mono hfiber
    _ = traceMaxAtom (μ q) := by rw [lintegral_const,measure_univ,mul_one]

/-- Countable full-mass support in each marginal gives countable full-mass
    support in the original source space. Every event is then measurable for
    the completed product, even when a source encoder is arbitrary. -/
theorem traceProductLaw_nullMeasurable_of_countable_support {s : ℕ} {d : Fin s → ℕ}
    (μ : RawCoord d → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)]
    (K : RawCoord d → Set ℝ) (hK : ∀ p, (K p).Countable)
    (hμ : ∀ p, μ p (K p)ᶜ = 0) (E : Set (Source d)) :
    NullMeasurableSet E (traceProductLaw μ) := by
  let A := pi univ K
  let e := MeasurableEquiv.piCurry (fun (i : Fin s) (_ : Fin (d i)) => ℝ)
  let C := e '' A
  have hC : C.Countable := (Set.countable_univ_pi hK).image e
  have hA : (Measure.pi μ) A = 1 := by
    change (Measure.pi μ) (pi univ K) = 1
    rw [Measure.pi_pi]
    exact Finset.prod_eq_one fun p _ => (prob_compl_eq_zero_iff (hK p).measurableSet).mp (hμ p)
  have hpre : e ⁻¹' C = A := Set.preimage_image_eq _ e.injective
  have hCcompl : traceProductLaw μ Cᶜ = 0 := by
    apply (prob_compl_eq_zero_iff hC.measurableSet).mpr
    calc
      _ = (Measure.pi μ) (e ⁻¹' C) :=
        ((trace_curry_preserving μ).measure_preimage hC.measurableSet.nullMeasurableSet).symm
      _ = 1 := hpre.symm ▸ hA
  have hsplit : E = (E ∩ C) ∪ (E \ C) := by
    ext x
    simp
  have hm : MeasurableSet (E ∩ C) := (hC.mono inter_subset_right).measurableSet
  have hnull : traceProductLaw μ (E \ C) = 0 :=
    measure_mono_null (fun _ hx => hx.2) hCcompl
  exact hsplit ▸ hm.nullMeasurableSet.union_null hnull

section Affine

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- Borel encoders give measurable frozen success on all raw inputs. Only
    the frozen downstream affine residual and the designated source maps enter. -/
theorem affine_trace_exact_measurable (R : SourceLayout G) (f : Linear G d b)
    (bias : Values d b G) (enc : ∀ i, Block (d i) → WireBlock G R d b i)
    (henc : ∀ i, Measurable (enc i)) : MeasurableSet {x | TraceExactAt G R f bias enc x} := by
  have hwire : Measurable (fun x : Source d => fun i => enc i (x i)) :=
    measurable_pi_iff.mpr fun i => (henc i).comp (measurable_pi_apply i)
  have hres : Measurable (fun x : Source d =>
      linearTraceResidual G R f (x,fun i => enc i (x i)) + traceBias G R f bias) :=
    ((linearTraceResidual G R f).continuous.measurable.comp (measurable_id.prodMk hwire)).add measurable_const
  have he : {x | TraceExactAt G R f bias enc x} =
      {x | linearTraceResidual G R f (x,fun i => enc i (x i)) + traceBias G R f bias = 0} := by
    ext x
    exact trace_exact_iff_residual G R f bias enc x
  rw [he]
  exact measurableSet_eq_fun hres measurable_const

/-- With arbitrary independently sampled raw coordinates, a trace below
    linear feasibility has one blocking coordinate. Its marginal alone
    bounds all measurable (including completed-measurable) trace events. -/
theorem affine_trace_atom_coordinate (R : SourceLayout G) (f : Linear G d b)
    (bias : Values d b G) (enc : ∀ i, Block (d i) → WireBlock G R d b i)
    (hno : ¬ ∃ g : Linear G d b, Exact G univ (fun v => g v)) :
    ∃ p : RawCoord d, ∀ (μ : RawCoord d → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)]
      (E : Set (Source d)), NullMeasurableSet E (traceProductLaw μ) →
      E ⊆ {x | TraceExactAt G R f bias enc x} → traceProductLaw μ E ≤ traceMaxAtom (μ p) := by
  classical
  obtain ⟨i,k,ℓ,hann,hk⟩ := trace_obstructing_coordinate G R f hno
  let p : RawCoord d := ⟨i,k⟩
  refine ⟨p,fun μ _ E hE hsubset => ?_⟩
  obtain ⟨M,hME,hM,hEq⟩ := hE.exists_measurable_subset_ae_eq
  let e := MeasurableEquiv.piCurry (fun (i : Fin s) (_ : Fin (d i)) => ℝ)
  have hm : MeasurableSet (e ⁻¹' M) := e.measurable hM
  rw [← measure_congr hEq,← (trace_curry_preserving μ).measure_preimage hM.nullMeasurableSet]
  apply trace_fiber_mass μ p hm
  intro x hx y hy hxy
  exact affine_trace_coordinate_unique G R f bias enc ℓ hann hk (hsubset (hME hx)) (hsubset (hME hy)) hxy

/-- A finite family can use distinct source layouts and separate source
    encoders. The event for a trace may impose additional execution guards. -/
theorem affine_traces_atom_bound {T : ℕ} (R : Fin T → SourceLayout G) (f : Fin T → Linear G d b)
    (bias : Fin T → Values d b G) (enc : ∀ t i, Block (d i) → WireBlock G (R t) d b i)
    (hno : ¬ ∃ g : Linear G d b, Exact G univ (fun v => g v))
    (μ : RawCoord d → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)]
    (E : Fin T → Set (Source d)) (hE : ∀ t, NullMeasurableSet (E t) (traceProductLaw μ))
    (hwin : ∀ t, E t ⊆ {x | TraceExactAt G (R t) (f t) (bias t) (enc t) x})
    {η : ℝ≥0∞} (hη : ∀ p x, μ p {x} ≤ η) :
    traceProductLaw μ (⋃ t, E t) ≤ (T : ℝ≥0∞) * η := by
  calc
    _ ≤ ∑ t, traceProductLaw μ (E t) := by
      simpa only [tsum_fintype] using (measure_iUnion_le E : traceProductLaw μ (⋃ t, E t) ≤ _)
    _ ≤ ∑ _ : Fin T, η := Finset.sum_le_sum fun t _ => by
      obtain ⟨p,hp⟩ := affine_trace_atom_coordinate G (R t) (f t) (bias t) (enc t) hno
      exact (hp μ (E t) (hE t) (hwin t)).trans (iSup_le (hη p))
    _ = _ := by simp [nsmul_eq_mul]

/-- Atomless marginals force zero mass on any finite measurable union of
    successful affine traces below linear feasibility. -/
theorem affine_traces_atomless {T : ℕ} (R : Fin T → SourceLayout G) (f : Fin T → Linear G d b)
    (bias : Fin T → Values d b G) (enc : ∀ t i, Block (d i) → WireBlock G (R t) d b i)
    (hno : ¬ ∃ g : Linear G d b, Exact G univ (fun v => g v))
    (μ : RawCoord d → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)] [∀ p, NullSingletonClass (μ p)]
    (E : Fin T → Set (Source d)) (hE : ∀ t, NullMeasurableSet (E t) (traceProductLaw μ))
    (hwin : ∀ t, E t ⊆ {x | TraceExactAt G (R t) (f t) (bias t) (enc t) x}) :
    traceProductLaw μ (⋃ t, E t) = 0 := by
  apply le_antisymm _ bot_le
  simpa using affine_traces_atom_bound G R f bias enc hno μ E hE hwin (η := 0) (fun p x => by simp)

/-- The whole frozen success union for Borel separate encoders, with no
    measurability hypothesis left to check on the affine residual. -/
theorem affine_traces_borel_atom_bound {T : ℕ}
    (R : Fin T → SourceLayout G) (f : Fin T → Linear G d b) (bias : Fin T → Values d b G)
    (enc : ∀ t i, Block (d i) → WireBlock G (R t) d b i) (henc : ∀ t i, Measurable (enc t i))
    (hno : ¬ ∃ g : Linear G d b, Exact G univ (fun v => g v))
    (μ : RawCoord d → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)]
    {η : ℝ≥0∞} (hη : ∀ p x, μ p {x} ≤ η) :
    traceProductLaw μ (⋃ t, {x | TraceExactAt G (R t) (f t) (bias t) (enc t) x}) ≤
      (T : ℝ≥0∞) * η :=
  affine_traces_atom_bound G R f bias enc hno μ _
    (fun t => (affine_trace_exact_measurable G (R t) (f t) (bias t) (enc t) (henc t)).nullMeasurableSet)
    (fun _ => Subset.rfl) hη

/-- The atomless Borel case applies to the whole frozen success union. -/
theorem affine_traces_borel_atomless {T : ℕ}
    (R : Fin T → SourceLayout G) (f : Fin T → Linear G d b) (bias : Fin T → Values d b G)
    (enc : ∀ t i, Block (d i) → WireBlock G (R t) d b i) (henc : ∀ t i, Measurable (enc t i))
    (hno : ¬ ∃ g : Linear G d b, Exact G univ (fun v => g v))
    (μ : RawCoord d → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)] [∀ p, NullSingletonClass (μ p)] :
    traceProductLaw μ (⋃ t, {x | TraceExactAt G (R t) (f t) (bias t) (enc t) x}) = 0 :=
  affine_traces_atomless G R f bias enc hno μ _
    (fun t => (affine_trace_exact_measurable G (R t) (f t) (bias t) (enc t) (henc t)).nullMeasurableSet)
    (fun _ => Subset.rfl)

/-- The discrete case of §5.3, allowing different countably supported
    marginals and arbitrary separate source encoders. -/
theorem affine_traces_discrete_atom_bound {T : ℕ}
    (R : Fin T → SourceLayout G) (f : Fin T → Linear G d b) (bias : Fin T → Values d b G)
    (enc : ∀ t i, Block (d i) → WireBlock G (R t) d b i)
    (hno : ¬ ∃ g : Linear G d b, Exact G univ (fun v => g v))
    (μ : RawCoord d → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)]
    (K : RawCoord d → Set ℝ) (hK : ∀ p, (K p).Countable) (hμ : ∀ p, μ p (K p)ᶜ = 0)
    {η : ℝ≥0∞} (hη : ∀ p x, μ p {x} ≤ η) :
    traceProductLaw μ (⋃ t, {x | TraceExactAt G (R t) (f t) (bias t) (enc t) x}) ≤
      (T : ℝ≥0∞) * η :=
  affine_traces_atom_bound G R f bias enc hno μ _
    (fun _t => traceProductLaw_nullMeasurable_of_countable_support μ K hK hμ _)
    (fun _ => Subset.rfl) hη

end Affine

#print axioms Network.trace_curry_preserving
#print axioms Network.affine_trace_atom_coordinate
#print axioms Network.affine_traces_atom_bound
#print axioms Network.affine_traces_atomless
#print axioms Network.affine_traces_borel_atom_bound
#print axioms Network.affine_traces_borel_atomless
#print axioms Network.affine_traces_discrete_atom_bound

end Network
