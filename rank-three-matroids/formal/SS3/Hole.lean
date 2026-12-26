import SS3.Gap
import SS3.RestorationCost
import SS3.UniqueHole
import Mathlib.Data.Nat.Prime.Defs

/-! A missing point cannot complete a prime local period. -/
open Set Journal.Weights
namespace SS3

variable {G E : Type*} [AddCommGroup G] [Finite G] [Finite E]
variable {M : Matroid E} {W : E → Set G} {X J : AddSubgroup G}

theorem prime_meet_one (X J : AddSubgroup G) (hp : Nat.Prime (Nat.card X)) (hn : ¬ X ≤ J) :
    Nat.card (X ⊓ J : AddSubgroup G) = 1 := by
  have hd := AddSubgroup.card_dvd_of_le (inf_le_left : X ⊓ J ≤ X)
  refine ((Nat.dvd_prime hp).mp hd).resolve_right fun h => hn ?_
  have he : X ⊓ J = X := AddSubgroup.eq_of_le_of_card_ge inf_le_left h.ge
  exact he ▸ (inf_le_right : X ⊓ J ≤ J)

/-- A single hole and a disjoint actual subgroup force too much restoration. -/
theorem Bad.no_disjoint_single_hole (hb : Bad M W) (hX : Actual M W X)
    (hJ : Actual M W J) (hn : ¬ X ≤ J)
    (hd : Nat.card (X ⊓ J : AddSubgroup G) = 1) {y : G} (hy : y ∉ sums M W)
    (hp : X ≤ periods (insert y (sums M W))) : False := by
  let S := sums M W
  let R := profile M W
  let q := Nat.card X
  let h := Nat.card J
  obtain ⟨z,hz,hz'⟩ := realization_core hb hJ hn
  have hyz : y - z ∈ X := by
    by_contra hbad
    apply hz'
    intro x hx
    have hzS := core_subset J S hz
    have hm := (mem_periods.mp (hp hx) z).mpr (mem_insert_of_mem y hzS)
    rcases Set.mem_insert_iff.mp hm with he | hs
    · exact (hbad (by rw [← he,add_sub_cancel_left]; exact hx)).elim
    · exact hs
  obtain ⟨hc,_⟩ := core_insert_single_hole S X J y z hy hp hz hyz
  have hcard : Nat.card (X ⊔ J : AddSubgroup G) = q * h := by
    simpa only [hd,Nat.mul_one] using card_sup_mul_inf X J
  have hcore : (core X S).ncard + q ≤ (insert y S).ncard := by
    have hsub : core X S ⊆ insert y S := (core_subset _ _).trans (subset_insert _ _)
    have hlt : (core X S).ncard < (insert y S).ncard :=
      Set.ncard_lt_ncard ⟨hsub,fun h => hy (core_subset X S (h (mem_insert _ _)))⟩
    by_contra hh
    exact no_gap_between_multiples (card_dvd_ncard_core X S) (card_dvd_of_periods X _ hp) hlt
      (Nat.lt_of_not_ge hh)
  have hi : (insert y S).ncard = S.ncard + 1 := Set.ncard_insert_of_notMem hy
  have h0 : S.ncard + 3 ≤ total R := hb.total_excess
  have h1 := restore_total_ge X R
  have h2 : total (restore X R) ≤ (core X S).ncard + 2 * q := hb.envelope hX
  have h3 : total (restore J R) ≤ (core J S).ncard + 2 * h := hb.envelope hJ
  have hlt : (insert y S).ncard < total (restore X R) := by omega
  have h4 := hb.completed_gap hp hlt J
  rw [hc,hcard] at h4
  have h5 := total_restore_lipschitz J R (restore X R) (le_restore _ _)
  have h6 := Nat.mul_le_mul_left h (show total (restore X R) - total R + 2 ≤ q by omega)
  rw [Nat.mul_add,Nat.mul_comm h q] at h6
  have hh : 1 < h := hb.order_gt_one hJ
  change (core J S).ncard + h + q * h ≤ total (restore J (restore X R)) at h4
  change total (restore J (restore X R)) ≤ total (restore J R) +
    h * (total (restore X R) - total R) at h5
  omega

theorem Bad.no_single_hole_prime (hb : Bad M W) (hX : Actual M W X)
    (hp : Nat.Prime (Nat.card X)) {y : G} (hy : y ∉ sums M W)
    (hi : X ≤ periods (insert y (sums M W))) : False := by
  have hx : X ≠ ⊥ := fun h => (hb.order_gt_one hX).ne (X.eq_bot_iff_card.mp h).symm
  obtain ⟨J,hJ,hn⟩ := exists_actual_not_ge hb hx
  exact hb.no_disjoint_single_hole hX hJ hn (prime_meet_one X J hp hn) hy hi

end SS3
