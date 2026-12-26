import SectorEffort.Reduction

namespace Journal.SectorEffort.FineSectors

open Gaussian Comparison Profitable Set
open scoped Function

noncomputable section

variable {d : ℕ} {s ρ σ η ε t ζ : ℝ} (F : FineSectors d s ρ σ η ε t ζ)

/-- The fine-bin event in the coordinates of the local sender measurement. -/
def mark (k : F.Index) : Set (SenderMark d) :=
  (retainedMark d σ η ε t ∩ (fun m : SenderMark d => (observationScale t)⁻¹ • m.2) ⁻¹'
    F.sectors.cell k.1) ∩ Prod.snd ⁻¹' (F.bins k.1).cell k.2

theorem event_eq_preimage_mark (k : F.Index) : F.event k = senderMark ⁻¹' F.mark k := rfl

theorem mark_measurable (k : F.Index) : MeasurableSet (F.mark k) := by
  have hs : Measurable (fun m : SenderMark d => (observationScale t)⁻¹ • m.2) := by fun_prop
  exact ((retainedMark_measurable d σ η ε t).inter
    ((F.sectors.measurable k.1).preimage hs)).inter
    (((F.bins k.1).measurable_cell k.2).preimage measurable_snd)

theorem mark_subset_retained (k : F.Index) : F.mark k ⊆ retainedMark d σ η ε t :=
  fun _ hm => hm.1.1

theorem mark_subset_discarded (k : F.Index) :
    F.mark k ⊆ Localization.discarded (affineSlope σ t) (observationScale t / 4) :=
  fun _ hm => (F.mark_subset_retained k hm).1.1

theorem mark_scaled_mem_sector {k : F.Index} {m : SenderMark d} (hm : m ∈ F.mark k) :
    (observationScale t)⁻¹ • m.2 ∈ F.sectors.cell k.1 := hm.1.2

theorem mark_signal_mem_bin {k : F.Index} {m : SenderMark d} (hm : m ∈ F.mark k) :
    m.2 ∈ (F.bins k.1).cell k.2 := hm.2

theorem representative_mark_mem (k : F.Index) : senderMark (F.representative k) ∈ F.mark k :=
  F.representative_mem k

theorem mark_pairwiseDisjoint : Pairwise (Disjoint on F.mark) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro m hi hj
  let q : Transcript d := ((m.1, 0), (m.2, 0))
  exact Set.disjoint_left.mp (F.event_pairwiseDisjoint hij)
    (show q ∈ F.event i from hi) (show q ∈ F.event j from hj)

#print axioms mark
#print axioms event_eq_preimage_mark
#print axioms mark_measurable
#print axioms mark_subset_retained
#print axioms mark_subset_discarded
#print axioms mark_scaled_mem_sector
#print axioms mark_signal_mem_bin
#print axioms representative_mark_mem
#print axioms mark_pairwiseDisjoint

end
end Journal.SectorEffort.FineSectors
