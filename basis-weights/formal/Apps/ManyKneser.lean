import Apps.InfiniteSum
import Apps.Localization

open Set Journal.Weights
open scoped BigOperators Pointwise

namespace SS3

variable {G : Type*} [AddCommGroup G] {ι : Type*}

/-- Each summand of an aperiodic finite sum of sets is aperiodic. -/
theorem aperiodic_of_mem_finset_sum (t : Finset ι) (s : ι → Set G)
    (ha : Aperiodic (∑ j ∈ t, s j)) {i : ι} (hi : i ∈ t) : Aperiodic (s i) := by
  classical
  have hSum : Aperiodic (s i + ∑ j ∈ t.erase i, s j) := by
    rwa [Finset.add_sum_erase t s hi]
  exact periods_subleft hSum

/-- Kneser's inequality for an aperiodic sum of finitely many nonempty finite sets. -/
theorem kneser_finset (t : Finset ι) (s : ι → Set G)
    (hf : ∀ i, (s i).Finite) (hne : ∀ i, (s i).Nonempty)
    (ha : Aperiodic (∑ i ∈ t, s i)) :
    (∑ i ∈ t, (s i).ncard) + 1 ≤ (∑ i ∈ t, s i).ncard + t.card := by
  classical
  have hSum (u : Finset ι) :
      (∑ i ∈ u, s i).Finite ∧ (∑ i ∈ u, s i).Nonempty ∧
        (Aperiodic (∑ i ∈ u, s i) →
          (∑ i ∈ u, (s i).ncard) + 1 ≤ (∑ i ∈ u, s i).ncard + u.card) := by
    induction u using Finset.induction_on with
    | empty =>
        simp [← Set.singleton_zero]
    | @insert i u hi ih =>
        obtain ⟨huf, hune, hInd⟩ := ih
        simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
        refine ⟨(hf i).add huf, (hne i).add hune, ?_⟩
        intro haSum
        have hTail := hInd (periods_subright haSum)
        have hTwo := kneser_finite_sets (s i) (∑ j ∈ u, s j) (hne i) hune (hf i) huf haSum
        omega
  exact (hSum t).2.2 ha

end SS3
