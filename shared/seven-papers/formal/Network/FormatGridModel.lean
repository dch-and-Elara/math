import Network.FormatGeometry
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.NNRat.BigOperators

namespace Network

open Set MeasureTheory
open scoped _root_.Topology ENNReal NNReal

theorem format_pick_homogeneous_rectangle {s : ℕ} {X : Fin s → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : (i : Fin s) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {k : ℕ} (hk : 0 < k)
    (C : Fin k → (i : Fin s) → Set (X i)) (hm : ∀ j i, MeasurableSet (C j i))
    {η : ℝ} (hη : η ≤ (Measure.pi μ).real (⋃ j, univ.pi (C j))) :
    ∃ j, ∀ i, η/k ≤ (μ i).real (C j i) := by
  have hmass : ∃ j, η/k ≤ (Measure.pi μ).real (univ.pi (C j)) := by
    by_contra! hn
    have hek : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩, Finset.mem_univ _⟩
    have hlt : (∑ j : Fin k, (Measure.pi μ).real (univ.pi (C j))) < ∑ _ : Fin k, η/(k:ℝ) :=
      Finset.sum_lt_sum (fun j _ => (hn j).le) (hek.imp fun j hj => ⟨hj, hn j⟩)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0)] at hlt
    exact hlt.not_ge (hη.trans (measureReal_iUnion_fintype_le _))
  obtain ⟨j,hj⟩ := hmass
  refine ⟨j,fun i => hj.trans ?_⟩
  have hh : (Measure.pi μ).real (Function.eval i ⁻¹' C j i) = (μ i).real (C j i) :=
    (measurePreserving_eval μ i).measureReal_preimage (hm j i).nullMeasurableSet
  rw [← hh]
  exact measureReal_mono (fun x hx => hx i (mem_univ i))

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}
  (L : SourceLayout G)

/-- The finite raw graph of an arbitrary separately encoded grid. Values
    away from the finite grid do not enter its probability law. -/
noncomputable def formatGraphGrid (A : Finset ℝ)
    (enc : ∀ i, Block (d i) → WireBlock G L d b i) (i : Fin s) :
    Finset (FormatGraphSpace (d := d) (b := b) G L i) := by
  classical
  exact (Fintype.piFinset fun _ : Fin (d i) => A).map ⟨fun x => (x,enc i x), fun _ _ h => congrArg Prod.fst h⟩

noncomputable def formatGridLaw (A : Finset ℝ)
    (enc : ∀ i, Block (d i) → WireBlock G L d b i) (i : Fin s) :
    Measure (FormatGraphSpace (d := d) (b := b) G L i) :=
  Measure.uniformOfFinset (formatGraphGrid G L A enc i)

theorem format_graph_grid_mass_bound (A : Finset ℝ)
    (enc : ∀ i, Block (d i) → WireBlock G L d b i) (i : Fin s)
    (C : Set (FormatGraphSpace (d := d) (b := b) G L i)) :
    open Classical in
    (formatGridLaw G L A enc i).real C ≤
      (((Fintype.piFinset (fun _ : Fin (d i) => A)).filter
        (· ∈ Prod.fst '' C)).card : ℝ) / (A.card : ℝ)^(d i) := by
  classical
  let B := Fintype.piFinset (fun _ : Fin (d i) => A)
  let e : Block (d i) ↪ FormatGraphSpace (d := d) (b := b) G L i :=
    ⟨fun x => (x,enc i x), fun _ _ h => congrArg Prod.fst h⟩
  have hcard : ((B.map e).filter (· ∈ C)).card ≤ (B.filter (· ∈ Prod.fst '' C)).card := by
    rw [Finset.filter_map, Finset.card_map]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxB,hxC⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxB,⟨e x,hxC,rfl⟩⟩
  rw [formatGridLaw, measureReal_def, Measure.uniformOfFinset_apply]
  simp only [formatGraphGrid, ENNReal.toReal_div, ENNReal.toReal_natCast, Finset.card_map,
    Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- From the homogeneous rectangle and the quantifier-free projections,
    derive the power law on the actual independent graph laws. The
    rectangle can depend on the graph laws, whereas c, p, C, q must be
    uniform for the chosen downstream formula family. -/
theorem format_semialgebraic_grid_success (f : Analog G d b)
    (T : FormatCellTheory (FormatGraphSpace (d := d) (b := b) G L))
    (P : FormatProjectionTheory G L f T)
    (hno : ¬ ∃ g : Linear G d b, Exact G univ (fun v => g v))
    {A : Finset ℝ} (hA : A.Nonempty) (enc : ∀ i, Block (d i) → WireBlock G L d b i)
    {c C p q : ℝ} (hc : 0 < c) (hpq : 0 < p+q)
    {η : ℝ} (hη : 0 < η)
    (E : (i : Fin s) → Set (FormatGraphSpace (d := d) (b := b) G L i))
    (hE : univ.pi E ⊆ formatRelation G L f)
    (hMass : ∀ i, c*η^p ≤ (formatGridLaw G L A enc i).real (E i))
    (hChoice : ∀ i, (interior (Prod.fst '' E i)).Nonempty →
      ∃ g, P.Section i g ∧ ∀ x ∈ interior (Prod.fst '' E i), (x,g x) ∈ E i)
    (F : (i : Fin s) → Finset (MvPolynomial (Fin (d i)) ℝ))
    (hF : ∀ i, FormatSignConditions (F i) (Prod.fst '' E i))
    (hSize : ∀ i, (∑ a ∈ (F i).erase 0, (a.totalDegree : ℝ)) ≤ C*η^(-q)) :
    η ≤ (C/c) ^ (p+q)⁻¹ * (A.card : ℝ) ^ (-(p+q)⁻¹) := by
  classical
  have hthin : ∃ i, interior (Prod.fst '' E i) = ∅ := by
    by_contra! hfull
    have hn (i : Fin s) : (interior (Prod.fst '' E i)).Nonempty := hfull i
    choose g hg hsect using fun i => hChoice i (hn i)
    exact hno (format_rectangle_linear G L f E hE g (fun i => interior (Prod.fst '' E i))
      (fun _ => isOpen_interior) hn hsect (P.regular g hg))
  obtain ⟨i, hi⟩ := hthin
  apply format_power_success_bound (by exact_mod_cast hA.card_pos) hη hc hpq
  apply (hMass i).trans ((format_graph_grid_mass_bound G L A enc i (E i)).trans ?_)
  have hgrid := format_sign_grid_bound (F i) (hF i) hi A hA
  have hgrid' := (NNRat.cast_le (K := ℝ)).mpr hgrid
  simp only [NNRat.cast_div, NNRat.cast_pow, NNRat.cast_sum, NNRat.cast_natCast] at hgrid'
  exact hgrid'.trans (div_le_div_of_nonneg_right (hSize i) (by positivity))

#print axioms Network.format_semialgebraic_grid_success
#print axioms Network.format_pick_homogeneous_rectangle

end Network
