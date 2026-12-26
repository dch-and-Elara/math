import Gaussian.GaussianModel
import Mathlib.Order.Disjointed

namespace Journal.Partition

open Journal.Gaussian MeasureTheory Set
open scoped Function ENNReal BigOperators

variable {d : ℕ}

/-- The closed annulus in normalized signal coordinates. -/
def annulus (d : ℕ) (a δ : ℝ) : Set (Signal d) :=
  {x | |‖x‖ - a| ≤ δ}

theorem annulus_compact (d : ℕ) (a δ : ℝ) : IsCompact (annulus d a δ) := by
  apply (isCompact_closedBall (0 : Signal d) (a + δ)).of_isClosed_subset
  · exact isClosed_le (continuous_norm.sub continuous_const).abs continuous_const
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := (abs_le.mp (show |‖x‖ - a| ≤ δ from hx)).2
    linarith only [h]

/-- A finite internal net fixes the number of cells before the signal map and
good event are chosen. Each preimage is assigned to its first covering ball. -/
theorem finite_annular_partition {X : Type*} [MeasurableSpace X]
    (d : ℕ) (a δ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, ∃ c : Fin N → Signal d,
      (∀ i, c i ∈ annulus d a δ) ∧
      ∀ (f : X → Signal d) (G : Set X), Measurable f → MeasurableSet G →
        (∀ x ∈ G, f x ∈ annulus d a δ) →
        ∃ A : Fin N → Set X, (∀ i, MeasurableSet (A i)) ∧
          Pairwise (Disjoint on A) ∧ (⋃ i, A i) = G ∧
          ∀ i x, x ∈ A i → dist (f x) (c i) < ρ := by
  classical
  obtain ⟨S, hS, hfin, hcover⟩ := (annulus_compact d a δ).finite_cover_balls hρ
  let _ : Fintype S := hfin.fintype
  let e := Fintype.equivFin S
  let c : Fin (Fintype.card S) → Signal d := fun i => (e.symm i).1
  refine ⟨Fintype.card S, c, fun i => hS (e.symm i).2, ?_⟩
  intro f G hf hG hloc
  let U : Fin (Fintype.card S) → Set X := fun i => G ∩ f ⁻¹' Metric.ball (c i) ρ
  have hU (i : Fin (Fintype.card S)) : MeasurableSet (U i) :=
    hG.inter (Metric.isOpen_ball.measurableSet.preimage hf)
  refine ⟨disjointed U, ?_, disjoint_disjointed U, ?_, ?_⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact (hU i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hU j).compl)
  · rw [iUnion_disjointed]
    apply Set.Subset.antisymm
    · exact iUnion_subset fun _ => inter_subset_left
    · intro x hx
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcover (hloc x hx))
      obtain ⟨hzS, hzball⟩ := Set.mem_iUnion.mp hz
      refine Set.mem_iUnion.mpr ⟨e ⟨z, hzS⟩, hx, ?_⟩
      simpa [c] using hzball
  · intro i x hx
    exact (disjointed_subset U i hx).2

/-- The mass omitted by keeping the cells at or above the cutoff is bounded
by the number of original cells times the cutoff. -/
theorem light_cells_mass_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {N : ℕ} (A : Fin N → Set X) {G : Set X}
    (hcover : G ⊆ ⋃ i, A i) {T : ℝ} (hT : 0 ≤ T) :
    μ.real (G \ ⋃ i : {i : Fin N // ENNReal.ofReal T ≤ μ (A i)}, A i.1) ≤ (N : ℝ) * T := by
  classical
  let S := Finset.univ.filter fun i : Fin N => μ (A i) < ENNReal.ofReal T
  have hsub : (G \ ⋃ i : {i : Fin N // ENNReal.ofReal T ≤ μ (A i)}, A i.1) ⊆
      ⋃ i ∈ S, A i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx.1)
    have hlight : μ (A i) < ENNReal.ofReal T := lt_of_not_ge fun h =>
      hx.2 (Set.mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩)
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlight⟩, hi⟩
  calc
    _ ≤ μ.real (⋃ i ∈ S, A i) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ i ∈ S, μ.real (A i) := measureReal_biUnion_finset_le S A
    _ ≤ ∑ _i ∈ S, T := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hl := (Finset.mem_filter.mp hi).2
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl.le).trans_eq (ENNReal.toReal_ofReal hT)
    _ = (S.card : ℝ) * T := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)) hT

#print axioms finite_annular_partition
#print axioms light_cells_mass_le

end Journal.Partition
