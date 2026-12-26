import SS3.Rado
import SS3.Flat
import SS3.Model
import SS3.OnePartial

/-! A basis triple supported by high-rank fibres gives a full coset in the sumset. -/

open Set

namespace SS3

variable {E G : Type*} [Finite E] [AddCommGroup G]
variable {M : Matroid E} {W : E → Set G} {L : AddSubgroup G}

/-- Two high-rank orbits allow the translation to be assigned to either of the first two weights. -/
theorem high_triple (hb : Bad M W) {a b c : E} (hB : M.IsBase ({a, b, c} : Set E))
    {x y z : G} (hx : x ∈ W a) (hy : y ∈ W b) (hz : z ∈ W c)
    (hx2 : ∀ t ∈ orbit L x, 2 ≤ profile M W t) (hy2 : ∀ t ∈ orbit L y, 2 ≤ profile M W t)
    (hz2 : 2 ≤ profile M W z) : x + y + z ∈ core L (sums M W) := by
  intro t ht
  have hshift (u v : G) (hu : ∀ g ∈ orbit L u, 2 ≤ profile M W g)
      (hv : 2 ≤ profile M W v) (hvz : 3 ≤ rk M (fibre W v ∪ fibre W z)) :
      u + v + z + t ∈ sums M W := by
    have ht_orbit : u + t ∈ orbit L u := by
      simpa only [mem_orbit, add_sub_cancel_left] using ht
    have hu' : 2 ≤ rk M (fibre W (u + t)) := hu _ ht_orbit
    have hv' : 2 ≤ rk M (fibre W v) := hv
    have hone : 1 ≤ (2 : ℕ) := by decide
    have hsum := add_add_mem_sums_of_fibre_ranks (W := W) (x := u + t) (y := v) (z := z)
      hb.rank_eq (hone.trans hu') (hone.trans hv') (hone.trans hz2)
      (hu'.trans (rk_mono M subset_union_left)) (hu'.trans (rk_mono M subset_union_left))
      (hv'.trans (rk_mono M subset_union_left))
      (hvz.trans (rk_mono M (union_subset_union subset_union_right Subset.rfl)))
    simpa only [add_right_comm u t v, add_right_comm (u + v) t z] using hsum
  by_cases hz3 : 3 ≤ profile M W z
  · exact hshift x y hx2 (hy2 y (mem_orbit_self L y))
      (hz3.trans (rk_mono M subset_union_right))
  have hinsert (e : E) (he : e ∈ M.E) {v : G} (hv : v ∈ W e)
      (hout : e ∉ M.closure (fibre W z)) : 3 ≤ rk M (fibre W v ∪ fibre W z) := by
    have hsub : insert e (fibre W z) ⊆ fibre W v ∪ fibre W z :=
      insert_subset (Or.inl hv) subset_union_right
    have hle := rk_mono M hsub
    rw [rk_insert_step M e he (fibre W z), ite_eq_right hout] at hle
    exact (Nat.add_le_add_right hz2 1).trans hle
  by_cases ha : a ∈ M.closure (fibre W z)
  · have hb_out : b ∉ M.closure (fibre W z) := by
      intro hb_cl
      have hc_cl : c ∈ M.closure (fibre W z) :=
        M.mem_closure_of_mem' (X := fibre W z) hz (hB.subset_ground (by simp))
      have hsub : ({a, b, c} : Set E) ⊆ M.closure (fibre W z) :=
        insert_subset ha (insert_subset hb_cl (singleton_subset_iff.mpr hc_cl))
      have hle := rk_mono M hsub
      rw [rk, rk, hB.eRk_eq_eRank, M.eRk_closure_eq, ← rank, hb.rank_eq] at hle
      exact hz3 hle
    exact hshift x y hx2 (hy2 y (mem_orbit_self L y))
      (hinsert b (hB.subset_ground (by simp)) hy hb_out)
  · simpa only [add_comm y x] using hshift y x hy2 (hx2 x (mem_orbit_self L x))
      (hinsert a (hB.subset_ground (by simp)) hx ha)

end SS3
