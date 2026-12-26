import SS3.Gap
import SS3.MeetExact

namespace SS3

variable {E G : Type*} [AddCommGroup G]

noncomputable def defect [Finite G] (S : Set G) (R : G → ℕ) (X : AddSubgroup G) : ℕ :=
  total (restore X R) - (core X S).ncard

variable [Finite G] {M : Matroid E} {W : E → Set G}

private theorem Bad.core_add_three_le_restore (hb : Bad M W) (X : AddSubgroup G) :
    (core X (sums M W)).ncard + 3 ≤ total (restore X (profile M W)) :=
  (Nat.add_le_add_right (Set.ncard_le_ncard (core_subset X (sums M W))) 3).trans
    (hb.total_excess.trans (restore_total_ge X (profile M W)))

theorem Bad.defect_add (hb : Bad M W) (X : AddSubgroup G) :
    defect (sums M W) (profile M W) X + (core X (sums M W)).ncard =
      total (restore X (profile M W)) :=
  Nat.sub_add_cancel ((Nat.le_add_right _ 3).trans (hb.core_add_three_le_restore X))

theorem Bad.defect_ge_three (hb : Bad M W) (X : AddSubgroup G) :
    3 ≤ defect (sums M W) (profile M W) X :=
  Nat.le_sub_of_add_le' (hb.core_add_three_le_restore X)

theorem Bad.defect_dvd (hb : Bad M W) (X : AddSubgroup G) :
    Nat.card X ∣ defect (sums M W) (profile M W) X := by
  have h := invariant_dvd X _ (restore_invariant X (profile M W))
  rw [← hb.defect_add X] at h
  exact (Nat.dvd_add_iff_left (card_dvd_ncard_core X (sums M W))).mpr h

theorem Bad.defect_le [Finite E] (hb : Bad M W) {X : AddSubgroup G} (hX : Actual M W X) :
    defect (sums M W) (profile M W) X ≤ 2 * Nat.card X :=
  Nat.sub_le_iff_le_add'.mpr (hb.envelope hX)

theorem Bad.defect_lower (hb : Bad M W) (X : AddSubgroup G) :
    Nat.card X ≤ defect (sums M W) (profile M W) X :=
  Nat.le_of_dvd ((by decide : 0 < 3).trans_le (hb.defect_ge_three X)) (hb.defect_dvd X)

theorem Bad.defect_double (hb : Bad M W) {X : AddSubgroup G}
    (hn : ¬ defect (sums M W) (profile M W) X ≤ Nat.card X) :
    2 * Nat.card X ≤ defect (sums M W) (profile M W) X := by
  by_contra h
  exact no_gap_between_multiples (dvd_refl (Nat.card X)) (hb.defect_dvd X)
    (lt_of_not_ge hn) (by omega)

theorem Bad.defect_mono (hb : Bad M W) {X Y : AddSubgroup G} (h : X ≤ Y) :
    defect (sums M W) (profile M W) X ≤ defect (sums M W) (profile M W) Y := by
  have hcore := Set.ncard_le_ncard (core_antitone (sums M W) h)
  have hrestore : total (restore X (profile M W)) ≤ total (restore Y (profile M W)) := by
    calc
      _ ≤ total (restore Y (restore X (profile M W))) := restore_total_ge Y _
      _ = _ := by rw [← restore_sup_eq Y X, sup_of_le_left h]
  have hX := hb.defect_add X
  have hY := hb.defect_add Y
  omega

end SS3
