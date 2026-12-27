import Network.FormatGridModel
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace Network

open Set MeasureTheory
open scoped _root_.Topology ENNReal

/-- The uniform grid-fiber argument works for arbitrary independent laws
    once every exceptional coordinate set in the given formula family has
    the stated marginal bound. -/
theorem format_small_product_mass {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : (i : Fin n) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (P : (i : Fin n) → Set (X i) → Prop)
    (q : Fin n → ℝ≥0∞) (hq : ∀ i A, P i A → μ i A ≤ q i)
    {A : Set ((i : Fin n) → X i)} (hA : FormatSmall P A) : Measure.pi μ A ≤ ∑ i, q i := by
  induction n with
  | zero =>
    change A = ∅ at hA
    simp [hA]
  | succ n ih =>
    let i₀ : Fin (n+1) := 0
    let e := MeasurableEquiv.piFinSuccAbove X i₀
    let ν := Measure.pi fun i => μ (i₀.succAbove i)
    let T := e.symm ⁻¹' A
    obtain ⟨hAm,E,hEm,hE,hF⟩ := hA
    have hTm : MeasurableSet T := e.symm.measurable hAm
    have hpre : e ⁻¹' T = A := by ext x; simp [T]
    rw [← hpre, ← Measure.map_apply e.measurable hTm,
      (measurePreserving_piFinSuccAbove μ i₀).map_eq, Measure.prod_apply hTm]
    have hI (x : X i₀) : ν (Prod.mk x ⁻¹' T) ≤ E.indicator 1 x + ∑ i, q (i₀.succAbove i) := by
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact prob_le_one.trans le_self_add
      · rw [Set.indicator_of_notMem hx, zero_add]
        exact ih (fun i => μ (i₀.succAbove i)) (fun i => P (i₀.succAbove i))
          (fun i => q (i₀.succAbove i)) (fun i => hq (i₀.succAbove i)) (hF x hx)
    apply (lintegral_mono hI).trans
    rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hEm,
      lintegral_const, measure_univ, mul_one, Fin.sum_univ_succ]
    exact add_le_add (hq i₀ E hE) (le_refl _)

theorem format_uniform_grid_probability (A : Finset ℝ) (hA : A.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset A) := ⟨by
  rw [Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self, hA.card_ne_zero]⟩

theorem format_uniform_grid_product (A : Finset ℝ) (hA : A.Nonempty) (n : ℕ) :
    Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n => A) =
      Measure.pi (fun _ : Fin n => Measure.uniformOfFinset A) := by
  classical
  have : IsProbabilityMeasure (Measure.uniformOfFinset A) := format_uniform_grid_probability A hA
  symm
  apply Measure.pi_eq
  intro U _
  have he : ((Fintype.piFinset fun _ : Fin n => A).filter (· ∈ univ.pi U)) =
      Fintype.piFinset (fun i => A.filter (· ∈ U i)) := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Set.mem_pi, mem_univ, true_implies, forall_and]
  simp_rw [Measure.uniformOfFinset_apply]
  rw [he, Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [Nat.cast_prod, div_eq_mul_inv, Finset.prod_mul_distrib]
  rw [ENNReal.prod_inv_distrib]
  exact fun _ _ _ _ _ => Or.inl (by exact_mod_cast hA.card_ne_zero)

theorem format_raw_grid_fiber_bound {n : ℕ} (T : FormatFiberTheory (fun _ : Fin n => ℝ))
    (A : Finset ℝ) (hA : A.Nonempty) {C : ℕ}
    (hfinite : ∀ i E, T.localDef i E → T.localDim i E < 1 →
      open Classical in (A.filter (· ∈ E)).card ≤ C)
    {B : Set (Block n)} (hB : T.productDef id B) (hd : T.productDim id B < n) :
    Measure.pi (fun _ : Fin n => Measure.uniformOfFinset A) B ≤ (n:ℝ≥0∞)*((C:ℝ≥0∞)/(A.card:ℝ≥0∞)) := by
  classical
  let μ := Measure.uniformOfFinset A
  have : IsProbabilityMeasure μ := format_uniform_grid_probability A hA
  have hcert := format_small_of_dimension T (fun _ => univ) (fun _ => 1) id hB
    (fun _ _ _ _ => mem_univ _) (by simpa using hd)
  have hm (i : Fin n) (E : Set ℝ) (he : E ⊆ univ ∧ T.localDef i E ∧ T.localDim i E < 1) :
      μ E ≤ (C:ℝ≥0∞)/(A.card:ℝ≥0∞) := by
    have hc : ((A.filter (· ∈ E)).card:ℝ≥0∞) ≤ (C:ℝ≥0∞) := by
      exact_mod_cast hfinite i E he.2.1 he.2.2
    rw [show μ = Measure.uniformOfFinset A from rfl, Measure.uniformOfFinset_apply]
    simp only [div_eq_mul_inv]
    exact mul_le_mul_left hc _
  have h := format_small_product_mass (fun _ : Fin n => μ) _
    (fun _ => (C:ℝ≥0∞)/(A.card:ℝ≥0∞)) hm hcert
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ} (L : SourceLayout G)

theorem format_graph_grid_thin_mass (A : Finset ℝ) (hA : A.Nonempty)
    (enc : ∀ i, Block (d i) → WireBlock G L d b i) (i : Fin s)
    (E : Set (FormatGraphSpace (d := d) (b := b) G L i))
    (T : FormatFiberTheory (fun _ : Fin (d i) => ℝ)) {C : ℕ}
    (hfinite : ∀ j U, T.localDef j U → T.localDim j U < 1 →
      open Classical in (A.filter (· ∈ U)).card ≤ C)
    (hP : T.productDef id (Prod.fst '' E)) (hd : T.productDim id (Prod.fst '' E) < d i) :
    (formatGridLaw G L A enc i).real E ≤ (d i:ℝ)*((C:ℝ)/(A.card:ℝ)) := by
  classical
  have h := format_raw_grid_fiber_bound T A hA hfinite hP hd
  rw [← format_uniform_grid_product A hA (d i), Measure.uniformOfFinset_apply,
    Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have h' := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_pow] at h'
  exact (format_graph_grid_mass_bound G L A enc i E).trans h'

/-- Transfer distal density to the actual finite graph model. The constants
    control only the definable projection families selected by density.
    The conclusion holds at every grid size exceeding the stated margin. -/
theorem format_distal_grid_success_lt (f : Analog G d b)
    (T : FormatCellTheory (FormatGraphSpace (d := d) (b := b) G L))
    (P : FormatProjectionTheory G L f T)
    (hno : ¬ ∃ g : Linear G d b, Exact G univ (fun v => g v))
    {A : Finset ℝ} (hA : A.Nonempty) (enc : ∀ i, Block (d i) → WireBlock G L d b i)
    {η δ : ℝ} {C : Fin s → ℕ} (hsize : ∀ i, (d i:ℝ)*((C i:ℝ)/A.card) < δ)
    (D : (i : Fin s) → FormatFiberTheory (fun _ : Fin (d i) => ℝ))
    (hfinite : ∀ i j U, (D i).localDef j U → (D i).localDim j U < 1 →
      open Classical in (A.filter (· ∈ U)).card ≤ C i)
    (hPick : η ≤ (Measure.pi (formatGridLaw G L A enc)).real (formatRelation G L f) →
      ∃ E : (i : Fin s) → Set (FormatGraphSpace (d := d) (b := b) G L i),
        univ.pi E ⊆ formatRelation G L f ∧
        (∀ i, δ ≤ (formatGridLaw G L A enc i).real (E i)) ∧
        (∀ i, (D i).productDef id (Prod.fst '' E i)) ∧
        (∀ i, interior (Prod.fst '' E i) = ∅ → (D i).productDim id (Prod.fst '' E i) < d i) ∧
        (∀ i, (interior (Prod.fst '' E i)).Nonempty →
          ∃ g, P.Section i g ∧ ∀ x ∈ interior (Prod.fst '' E i), (x,g x) ∈ E i)) :
    (Measure.pi (formatGridLaw G L A enc)).real (formatRelation G L f) < η := by
  by_contra! hη
  obtain ⟨E,hE,hM,hD,hthin,hchoice⟩ := hPick hη
  have hn (i : Fin s) : (interior (Prod.fst '' E i)).Nonempty := by
    by_contra! he
    exact (hsize i).not_ge ((hM i).trans (format_graph_grid_thin_mass G L A hA enc i (E i)
      (D i) (hfinite i) (hD i) (hthin i he)))
  choose g hg hsect using fun i => hchoice i (hn i)
  exact hno (format_rectangle_linear G L f E hE g (fun i => interior (Prod.fst '' E i))
    (fun _ => isOpen_interior) hn hsect (P.regular g hg))

#print axioms Network.format_raw_grid_fiber_bound
#print axioms Network.format_graph_grid_thin_mass
#print axioms Network.format_distal_grid_success_lt

end Network
