import SS3.Budget
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

open Set Journal.Weights
open scoped Pointwise

namespace SS3

variable {E G : Type*} [AddCommGroup G]
variable {M : Matroid E} {W : E → Set G} {X J : AddSubgroup G}

private theorem indep_pair_of_periods_ne (hs : Saturated M W) {e f : E}
    (he : M.IsNonloop e) (hf : M.IsNonloop f) (hne : periods (W e) ≠ periods (W f)) :
    M.Indep {e, f} := by
  have hlist {a b : E} (hb : b ∈ M.E) (h : b ∈ M.closure {a}) : W a ⊆ W b := by
    intro g hg
    have hsub : ({a} : Set E) ⊆ fibre W g := singleton_subset_iff.mpr hg
    exact (saturated_closure M W hs b hb g).mp (M.closure_subset_closure hsub h)
  have hf_not : f ∉ M.closure {e} := by
    intro hf_mem
    have he_mem := hf.mem_closure_singleton hf_mem
    exact hne (congrArg periods
      (Subset.antisymm (hlist hf.mem_ground hf_mem) (hlist he.mem_ground he_mem)))
  rw [Set.pair_comm]
  exact he.indep.insert_indep_iff.mpr (Or.inl ⟨hf.mem_ground, hf_not⟩)

private theorem list_periods_le_finset_sum (W : E → Set G) (B : Finset E) {e : E}
    (he : e ∈ B) : periods (W e) ≤ periods (∑ i ∈ B, W i) := by
  classical
  rw [← Finset.add_sum_erase B W he]
  let T : Set G := W e + ∑ i ∈ B.erase e, W i
  have htranslate (t : G) (ht : t ∈ periods (W e)) (g : G) (hg : g ∈ T) : g + t ∈ T := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hg
    rw [add_right_comm a b t]
    exact Set.add_mem_add ((mem_periods.mp ht a).mpr ha) hb
  intro t ht
  apply mem_periods.mpr
  intro g
  refine ⟨fun hg => ?_, htranslate t ht g⟩
  simpa only [add_assoc, add_neg_cancel, add_zero] using
    htranslate (-t) ((periods (W e)).neg_mem ht) (g + t) hg

/-- A fixed basis can realize a full coset of the join of two actual local groups. -/
theorem Bad.join_core_nonempty [Finite E] (hb : Bad M W)
    (hX : Actual M W X) (hJ : Actual M W J) :
    (core (X ⊔ J) (sums M W)).Nonempty := by
  obtain ⟨e, he, hXe⟩ := hX
  obtain ⟨f, hf, hJf⟩ := hJ
  obtain ⟨B, hB, heB, k, hkB, hJk⟩ :
      ∃ B : Set E, M.IsBase B ∧ e ∈ B ∧ ∃ k ∈ B, periods (W k) = J := by
    by_cases h : X = J
    · obtain ⟨B, hB, heB⟩ := he.exists_mem_isBase
      exact ⟨B, hB, heB, e, heB, hXe.trans h⟩
    · have hi := indep_pair_of_periods_ne hb.sat he hf
        (fun hp => h (hXe.symm.trans (hp.trans hJf)))
      obtain ⟨B, hB, hsub⟩ := hi.exists_isBase_superset
      exact ⟨B, hB, hsub (mem_insert e _), f, hsub (mem_insert_of_mem e (mem_singleton f)), hJf⟩
  let B' := (Set.toFinite B).toFinset
  have hcoe : (B' : Set E) = B := Set.Finite.coe_toFinset _
  let T := ∑ i ∈ B', W i
  have hT : T ⊆ sums M W := by
    intro s hs
    obtain ⟨w, hw, hsum⟩ := (Set.mem_finsetSum B' W s).mp hs
    exact ⟨B', hcoe.symm ▸ hB, w, fun i hi => hw hi, hsum⟩
  have hperiodX : X ≤ periods T := by
    rw [← hXe]
    exact list_periods_le_finset_sum W B' (show e ∈ (B' : Set E) from hcoe.symm ▸ heB)
  have hperiodJ : J ≤ periods T := by
    rw [← hJk]
    exact list_periods_le_finset_sum W B' (show k ∈ (B' : Set E) from hcoe.symm ▸ hkB)
  let w (i : E) := (hb.valid i).choose
  have hw : (∑ i ∈ B', w i) ∈ T :=
    Set.finsetSum_mem_finsetSum B' W w (fun i _ => (hb.valid i).choose_spec)
  exact ⟨_, subset_core hT (sup_le hperiodX hperiodJ) hw⟩

/-- In a bad instance the join of any two actual local groups is proper. -/
theorem Bad.join_ne_top [Finite E] [Finite G] (hb : Bad M W)
    (hX : Actual M W X) (hJ : Actual M W J) : X ⊔ J ≠ ⊤ := by
  intro htop
  obtain ⟨z, hz⟩ := hb.join_core_nonempty hX hJ
  rw [htop] at hz
  have hs : sums M W = univ := eq_univ_of_forall fun g => by
    have h := hz (g - z) (AddSubgroup.mem_top (g - z))
    rwa [add_comm z, sub_add_cancel] at h
  have hzero (x : X) : (x : G) = 0 := by
    apply hb.aper
    rw [hs]
    exact mem_periods.mpr (by simp)
  let : Subsingleton X := ⟨fun x y => Subtype.ext ((hzero x).trans (hzero y).symm)⟩
  exact (ne_of_gt (hb.order_gt_one hX)) (Nat.card_of_subsingleton (0 : X))

end SS3
