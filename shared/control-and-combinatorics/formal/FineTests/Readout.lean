import FineTests.Marks

namespace Journal.SectorEffort.FineSectors

open Gaussian Comparison Set Metric
open scoped Function

noncomputable section

variable {d : ℕ} {s ρ σ η ε t ζ : ℝ} (F : FineSectors d s ρ σ η ε t ζ)

/-- All actual sender marks belonging to the kept fine bins in this sector. -/
def sectorMarks (i : Fin F.sectors.count) : Set (SenderMark d) :=
  ⋃ k : Fin (F.bins i).count, F.mark ⟨i, k⟩

theorem mark_subset_sectorMarks (k : F.Index) : F.mark k ⊆ F.sectorMarks k.1 :=
  subset_iUnion (fun l => F.mark ⟨k.1, l⟩) k.2

theorem sectorMarks_measurable (i : Fin F.sectors.count) : MeasurableSet (F.sectorMarks i) :=
  MeasurableSet.iUnion fun k => F.mark_measurable ⟨i, k⟩

theorem sectorMarks_subset_discarded (i : Fin F.sectors.count) :
    F.sectorMarks i ⊆ Localization.discarded (affineSlope σ t) (observationScale t / 4) :=
  iUnion_subset fun k => F.mark_subset_discarded ⟨i, k⟩

theorem sectorMarks_signal_mem_region {i : Fin F.sectors.count} {m : SenderMark d}
    (hm : m ∈ F.sectorMarks i) : m.2 ∈ (F.bins i).region := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hm
  exact mem_iUnion.mpr ⟨k, F.mark_signal_mem_bin hk⟩

/-- Open output neighborhood using half of the gap to the other bins of the sector. -/
def readout (k : F.Index) : Set (Signal d) :=
  ⋃ u ∈ (F.bins k.1).cell k.2, ball u (t ^ (2 * ζ) / 2)

theorem readout_measurable (k : F.Index) : MeasurableSet (F.readout k) :=
  (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).measurableSet

theorem readout_pairwiseDisjoint (i : Fin F.sectors.count) :
    Pairwise (Disjoint on (fun k : Fin (F.bins i).count => F.readout ⟨i, k⟩)) := by
  intro k l hkl
  refine Set.disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨u, hu⟩ := mem_iUnion.mp hv
  obtain ⟨hu', hvu⟩ := mem_iUnion.mp hu
  obtain ⟨w, hw'⟩ := mem_iUnion.mp hw
  obtain ⟨hw'', hvw⟩ := mem_iUnion.mp hw'
  have hgap := (F.bins i).separation_le k l hkl u hu' w hw''
  have h₁ := mem_ball.mp hvu
  have h₂ := mem_ball.mp hvw
  linarith only [dist_triangle_left u w v, hgap, h₁, h₂]

theorem readout_miss_sq (ht : 0 ≤ t) {k : F.Index} {m : SenderMark d}
    (hm : m ∈ F.mark k) {v : Signal d} (hv : v ∈ (F.readout k)ᶜ) :
    (t ^ (2 * ζ) / 2) ^ 2 ≤ ‖m.2 - v‖ ^ 2 := by
  have hgap : t ^ (2 * ζ) / 2 ≤ dist v m.2 := by
    apply le_of_not_gt
    intro h
    exact hv (mem_iUnion.mpr ⟨m.2, mem_iUnion.mpr ⟨F.mark_signal_mem_bin hm, mem_ball.mpr h⟩⟩)
  rw [← dist_eq_norm, dist_comm]
  exact pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg ht _) (by norm_num)) hgap 2

#print axioms sectorMarks_measurable
#print axioms sectorMarks_subset_discarded
#print axioms sectorMarks_signal_mem_region
#print axioms readout_measurable
#print axioms readout_pairwiseDisjoint
#print axioms readout_miss_sq

end
end Journal.SectorEffort.FineSectors
