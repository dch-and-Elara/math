import SS3.Grid

open Set Journal.Weights

namespace SS3

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Completing a partial `P`-coset that meets the `J`-core grows that core by at
least one full `J`-coset. -/
theorem gain_of_missing_core {S T : Set G} {P J : AddSubgroup G}
    (hst : S ⊆ T) (ht : P ≤ periods T) {z : G}
    (hz : z ∈ core J S) (hz' : z ∉ core P S) :
    (core J S).ncard + Nat.card J ≤ (core J T).ncard := by
  have hmissing : ¬ orbit P z ⊆ S := fun h => hz' (mem_core_iff_orbit_subset.mpr h)
  obtain ⟨y, hy, hyS⟩ := Set.not_subset.mp hmissing
  have hyT : y ∈ core J T := row_in_completed_core hst ht hz hy
  have hsub : core J S ⊆ core J T := fun _ ha j hj => hst (ha j hj)
  have hlt : (core J S).ncard < (core J T).ncard :=
    ncard_lt_ncard (ssubset_of_subset_not_subset hsub
      (fun h => hyS (core_subset J S (h hyT)))) (Set.toFinite _)
  exact Nat.le_of_not_gt fun h =>
    no_gap_between_multiples (card_dvd_ncard_core J S) (card_dvd_ncard_core J T) hlt h

/-- Saturation supplies a partial coset crossing the actual local core whenever
the completion subgroup is not contained in the actual local group. -/
theorem Bad.completed_gain {E : Type*} {M : Matroid E} {W : E → Set G}
    {P J : AddSubgroup G} {T : Set G} (hb : Bad M W) (hJ : Actual M W J)
    (hn : ¬ P ≤ J) (hst : sums M W ⊆ T) (ht : P ≤ periods T) :
    (core J (sums M W)).ncard + Nat.card J ≤ (core J T).ncard := by
  obtain ⟨z, hz, hz'⟩ := realization_core hb hJ hn
  exact gain_of_missing_core hst ht hz hz'

end SS3
