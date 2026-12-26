import SS3.CoreCount
import SS3.CoreEqual
import SS3.CoreOrbit
import SS3.Tight
import SS3.Layer

/-! Equality in the core count forces a single exceptional row in the crossing
grid. This accounts for the entire defect increase under a join. -/
namespace SS3
open Set Journal.Weights
variable {G E : Type*} [AddCommGroup G] [Finite G] {M : Matroid E} {W : E → Set G}
variable {J L : AddSubgroup G}

omit [Finite G] in
private theorem crossing_subset {S : Set G} {z g : G} (hzg : z ∈ orbit J g)
    (hz : z ∈ core J S) (hn : z ∉ core L S) :
    orbit (J ⊓ L) z ⊆ (core (J ⊓ L) S \ core L S) ∩ orbit J g := by
  intro a ha
  have hJ : a ∈ orbit J z := ha.1
  have hL : a ∈ orbit L z := ha.2
  refine ⟨⟨core_antitone S inf_le_left (orbit_subset_of_periods (le_periods_core J S) hz hJ),
    fun h => hn ?_⟩, ?_⟩
  · apply mem_core_iff_orbit_subset.mpr
    rw [← orbit_eq_of_mem hL]
    exact mem_core_iff_orbit_subset.mp h
  · rw [← orbit_eq_of_mem hzg]
    exact hJ

variable [Finite E]

theorem LeastLow.crossing_full (hl : LeastLow M W L) (hb : Bad M W) (hj : Actual M W J)
    (hn : ¬ L ≤ J) {z : G} (hz : z ∈ core J (sums M W)) (hz' : z ∉ core L (sums M W)) :
    ∀ j ∈ J, j ∉ L → z+j ∈ core L (sums M W) := by
  let S := sums M W
  let B := core J S \ core (J ⊔ L) S
  let C := core (J ⊓ L) S \ core L S
  have hc : ∀ g ∈ B, Nat.card (J ⊓ L : AddSubgroup G) ≤ columnCount J C g := by
    intro g hg
    obtain ⟨a, hag, ha, ha'⟩ := core_crossing_shift hg
    rw [← ncard_orbit _ a]
    exact ncard_le_ncard (crossing_subset hag ha ha')
  have hzB : z ∈ B := ⟨hz,fun h => hz' (core_antitone S le_sup_right h)⟩
  have he := columnCount_of_eq J C B _ hc (hl.core_identity hb hj hn) z hzB
  have heq : orbit (J ⊓ L) z = C ∩ orbit J z := by
    apply eq_of_subset_of_ncard_le (crossing_subset (mem_orbit_self J z) hz hz')
    rw [ncard_orbit]
    exact he.le
  intro j hj' hjL
  by_contra hmiss
  have hjz : z+j ∈ orbit J z := by simpa only [mem_orbit,add_sub_cancel_left]
  have hzc : z+j ∈ core J S := orbit_subset_of_periods (le_periods_core J S) hz hjz
  have hm : z+j ∈ orbit (J ⊓ L) z := by
    rw [heq]
    exact ⟨⟨core_antitone S inf_le_left hzc,hmiss⟩,hjz⟩
  exact hjL (by simpa only [add_sub_cancel_left] using (show z+j-z ∈ L from hm.2))

theorem LeastLow.restore_join (hl : LeastLow M W L) (hb : Bad M W) (hj : Actual M W J)
    (hn : ¬ L ≤ J) :
    restore (J ⊔ L) (profile M W) = restore L (profile M W) := by
  obtain ⟨z,hz,hz'⟩ := realization_core hb hj hn
  have hk := orbit_gap_core hz hz' (hl.crossing_full hb hj hn hz hz')
  have hu : Low M W (J ⊔ L) := by
    rw [sup_comm]
    exact hb.low_join hl.1 (hb.defect_le hj) hn
  have h1 := hb.defect_add (J ⊔ L)
  have h2 := hb.defect_add L
  have h3 := hb.defect_lower L
  unfold Low at hu
  have hle := restore_incl (show L ≤ J ⊔ L from le_sup_right) (profile M W)
  exact (eq_of_total_eq hle (le_antisymm (total_mono hle) (by omega))).symm

theorem LeastLow.ceiling_le (hl : LeastLow M W L) (hb : Bad M W)
    {e : E} (he : M.IsNonloop e) (hn : ¬ L ≤ periods (W e)) (x : G) :
    ceilingProfile M W e x ≤ restore L (profile M W) x := by
  have hj : Actual M W (periods (W e)) := ⟨e,he,rfl⟩
  have ht := (hb.defect_eq_double_of_least_low hl (hb.defect_le hj) hn).1
  rw [(hb.tight_actual he ht).2]
  have h := restore_incl (show periods (W e) ≤ periods (W e) ⊔ L from le_sup_left)
    (profile M W) x
  rwa [hl.restore_join hb hj hn] at h

end SS3
