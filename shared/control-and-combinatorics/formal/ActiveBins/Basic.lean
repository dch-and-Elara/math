import FineTests.Marks
import SourceBins.Asymptotic

namespace Journal.ActiveBins

open Journal.Gaussian Journal.Comparison Journal.QuantumGeometry Journal.SectorEffort
open Journal.SourceBins Filter MeasureTheory Set
open scoped Function

noncomputable section

variable {d : ℕ} {s ρ σ η ε t ζ : ℝ}

/-- The projection band contains the full retained source range in every fine cell. -/
abbrev sourceBandRadius (σ t : ℝ) : ℝ :=
  (signalRadius σ + 2) * observationScale t

/-- A projection-bin index with sufficient full source probability and a witness
from the actual sender mark of the fine cell. -/
abbrev ActiveIndex (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index) :=
  {j : BinIndex (sourceBandRadius σ t) (t ^ ζ) //
    discardThreshold σ t κ ≤
      (sourceLaw d σ).real (sourceBin (unitDirection (F.center i)) (sourceBandRadius σ t) (t ^ ζ) j) ∧
    ∃ m ∈ F.mark i, m.1 ∈ sourceBin (unitDirection (F.center i)) (sourceBandRadius σ t) (t ^ ζ) j}

instance activeIndexFintype (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index) :
    Fintype (ActiveIndex F κ i) := Fintype.ofFinite _

/-- The full source bin used to condition the sender state. -/
def activeSet (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index)
    (j : ActiveIndex F κ i) : Set (Signal d) :=
  sourceBin (unitDirection (F.center i)) (sourceBandRadius σ t) (t ^ ζ) j.val

variable (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index)

theorem activeSet_measurable (j : ActiveIndex F κ i) : MeasurableSet (activeSet F κ i j) :=
  measurableSet_sourceBin _ _ _ _

theorem activeUnion_measurable : MeasurableSet (⋃ j, activeSet F κ i j) :=
  MeasurableSet.iUnion (activeSet_measurable F κ i)

theorem activeSet_pairwiseDisjoint (ht : 0 < t) : Pairwise (Disjoint on activeSet F κ i) := by
  intro a b hab
  exact sourceBin_pairwiseDisjoint _ _ (Real.rpow_pos_of_pos ht ζ)
    (fun h => hab (Subtype.ext h))

theorem activeSet_mass_ge (j : ActiveIndex F κ i) :
    rareMassScale σ t * t ^ κ ≤ (sourceLaw d σ).real (activeSet F κ i j) :=
  j.property.1

theorem activeSet_mass_pos (ht : 0 < t) (hP : 0 < rareMassScale σ t) (j : ActiveIndex F κ i) :
    0 < (sourceLaw d σ).real (activeSet F κ i j) :=
  (mul_pos hP (Real.rpow_pos_of_pos ht κ)).trans_le (activeSet_mass_ge F κ i j)

theorem activeSet_has_mark (j : ActiveIndex F κ i) :
    ∃ m ∈ F.mark i, m.1 ∈ activeSet F κ i j :=
  j.property.2

theorem activeSet_projection_diff {j : ActiveIndex F κ i} {x y : Signal d}
    (hx : x ∈ activeSet F κ i j) (hy : y ∈ activeSet F κ i j) :
    |projection (unitDirection (F.center i)) x - projection (unitDirection (F.center i)) y| ≤ t ^ ζ :=
  sourceBin_projection_diff hx hy

/-- The active indices are a subtype of the physical projection grid. -/
theorem eventually_activeIndex_card_le (d : ℕ) (σ : ℝ) {ζ : ℝ}
    (hσ : 1 / 2 < σ) (hζ : 0 < ζ) :
    ∀ᶠ t in cheapLimit, ∀ (s ρ η ε κ : ℝ) (F : FineSectors d s ρ σ η ε t ζ) (i : F.Index),
      (Fintype.card (ActiveIndex F κ i) : ℝ) ≤ t ^ (-(2 * ζ)) := by
  have hC : 0 ≤ signalRadius σ + 2 := by linarith [signalRadius_gt_two hσ]
  filter_upwards [eventually_projection_binCount_le (signalRadius σ + 2) ζ hC hζ] with t hcount
  intro s ρ η ε κ F i
  have hsub : Fintype.card (ActiveIndex F κ i) ≤ binCount (sourceBandRadius σ t) (t ^ ζ) :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
  exact (Nat.cast_le.mpr hsub).trans hcount

end

end Journal.ActiveBins