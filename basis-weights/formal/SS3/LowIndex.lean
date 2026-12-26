import SS3.CoreGain
import SS3.Lattice

open Set

namespace SS3

variable {E G : Type*} [AddCommGroup G] [Finite G]
variable {M : Matroid E} {W : E → Set G} {P L : AddSubgroup G}

local notation "S" => sums M W
local notation "R" => profile M W

private theorem restore_totals_of_least_low (hl : LeastLow M W L) (hb : Bad M W)
    (hp : Narrow M W P) (hle : P < L) :
    2 * Nat.card P + (core P S).ncard = total (restore P R) ∧
      Nat.card L + (core L S).ncard = total (restore L R) ∧
      (∀ g, restore P R g ≤ restore L R g) := by
  have hnot : ¬ Low M W P := fun h => hle.not_ge (hl.2 P h)
  have hP : defect S R P = 2 * Nat.card P := (hb.defect_double hnot).antisymm' hp
  have hL : defect S R L = Nat.card L := hl.1.antisymm (hb.defect_lower L)
  refine ⟨?_, ?_, fun g => ?_⟩
  · simpa only [hP] using hb.defect_add P
  · simpa only [hL] using hb.defect_add L
  · apply restore_le
    intro x hx
    exact (le_restore L R (g + x)).trans_eq (restore_invariant L R g x (hle.le hx))

/-- A narrow subgroup strictly below the least low subgroup has index at
least three when its core has a point outside the least low core. -/
theorem LeastLow.index_ge_three (hl : LeastLow M W L) (hb : Bad M W)
    (hp : Narrow M W P) (hle : P < L)
    (hz : ∃ z ∈ core P (sums M W), z ∉ core L (sums M W)) :
    3 * Nat.card P ≤ Nat.card L := by
  obtain ⟨z, hzP, hzL⟩ := hz
  obtain ⟨hP, hL, hmono⟩ := restore_totals_of_least_low hl hb hp hle
  have htotal := total_mono hmono
  have hcore := larger_core_card hle.le hzP hzL
  omega

/-- At index three all restoration values agree and the gain in the core
is exactly one coset of the smaller subgroup. -/
theorem LeastLow.index_three_restore_and_core (hl : LeastLow M W L) (hb : Bad M W)
    (hp : Narrow M W P) (hle : P < L)
    (hz : ∃ z ∈ core P (sums M W), z ∉ core L (sums M W))
    (hindex : Nat.card L = 3 * Nat.card P) :
    restore P R = restore L R ∧ ∃ z, core P S \ core L S = orbit P z := by
  obtain ⟨z, hzP, hzL⟩ := hz
  obtain ⟨hP, hL, hmono⟩ := restore_totals_of_least_low hl hb hp hle
  have htotal := total_mono hmono
  have hcore := larger_core_card hle.le hzP hzL
  refine ⟨eq_of_total_eq hmono (by omega), z, ?_⟩
  have horbit : orbit P z ⊆ core P S \ core L S := by
    intro u hu
    refine ⟨orbit_subset_of_periods (le_periods_core P S) hzP hu, fun huL => hzL ?_⟩
    have hu' : u ∈ orbit L z := mem_orbit.mpr (hle.le (mem_orbit.mp hu))
    apply mem_core_iff_orbit_subset.mpr
    rw [← orbit_eq_of_mem hu']
    exact mem_core_iff_orbit_subset.mp huL
  have hsplit := ncard_sdiff_add_ncard_of_subset (core_antitone S hle.le)
  apply (eq_of_subset_of_ncard_le horbit ?_).symm
  rw [ncard_orbit]
  omega

end SS3
