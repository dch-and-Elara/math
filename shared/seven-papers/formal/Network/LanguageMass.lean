import Network.LanguageFiber
namespace Network.Language
open Set MeasureTheory
open scoped ENNReal
noncomputable section

theorem small_mass {n C : ℕ} (A : Finset ℝ) (hA : A.Nonempty)
    {B : Set (Block n)} (hcert : Small C B) :
    Measure.pi (fun _ : Fin n => Measure.uniformOfFinset A) B ≤
      (n:ℝ≥0∞)*((C:ℝ≥0∞)/(A.card:ℝ≥0∞)) := by
  classical
  let μ := Measure.uniformOfFinset A
  have : IsProbabilityMeasure μ := format_uniform_grid_probability A hA
  have hm (i : Fin n) (E : Set ℝ) (he : E.Finite ∧ E.ncard ≤ C) :
      μ E ≤ (C:ℝ≥0∞)/(A.card:ℝ≥0∞) := by
    have hsub : (↑(A.filter (· ∈ E)) : Set ℝ) ⊆ E :=
      fun _ h => (Finset.mem_filter.mp h).2
    have h := (ncard_le_ncard hsub he.1).trans he.2
    rw [ncard_coe_finset] at h
    rw [show μ = Measure.uniformOfFinset A from rfl, Measure.uniformOfFinset_apply]
    simp only [div_eq_mul_inv]
    exact mul_le_mul_left (by exact_mod_cast h) _
  have h := format_small_product_mass (fun _ : Fin n => μ) _
    (fun _ => (C:ℝ≥0∞)/(A.card:ℝ≥0∞)) hm hcert
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}
  (L : SourceLayout G)

theorem small_graph_mass (A : Finset ℝ) (hA : A.Nonempty)
    (enc : ∀ i, Block (d i) → WireBlock G L d b i) (i : Fin s)
    (E : Set (FormatGraphSpace (d := d) (b := b) G L i))
    {C : ℕ} (hB : Small C (Prod.fst '' E)) :
    (formatGridLaw G L A enc i).real E ≤ (d i:ℝ)*((C:ℝ)/(A.card:ℝ)) := by
  classical
  have h := small_mass A hA hB
  rw [← format_uniform_grid_product A hA (d i),Measure.uniformOfFinset_apply,
    Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  have h' := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_natCast,Nat.cast_pow] at h'
  exact (format_graph_grid_mass_bound G L A enc i E).trans h'

theorem finite_graph {A : Finset ℝ} (hA : A.Nonempty)
    (enc : ∀ i, Block (d i) → WireBlock G L d b i) (i : Fin s) :
    (formatGraphGrid G L A enc i).Nonempty := by
  obtain ⟨a,ha⟩ := hA
  apply Finset.Nonempty.map
  exact ⟨fun _ => a,Fintype.mem_piFinset.mpr fun _ => ha⟩

end
#print axioms small_graph_mass
#print axioms finite_graph
end Network.Language
