import SS3.OrderTwo

/-! Comparing two periodic envelopes by the divisibility of both completions. -/
open Set Journal.Weights
namespace SS3

variable {G E : Type*} [AddCommGroup G] [Finite G]
variable {M : Matroid E} {W : E → Set G} {X J : AddSubgroup G}

theorem restore_total_ge (X : AddSubgroup G) (R : G → ℕ) :
    total R ≤ total (restore X R) := total_mono (le_restore X R)

theorem partial_add_core (X : AddSubgroup G) (S : Set G) :
    partialMass S X + (core X S).ncard = S.ncard :=
  ncard_sdiff_add_ncard_of_subset (core_subset X S)

/-- Congruences for a local subgroup use the number of full cosets. -/
theorem local_residue {S : Set G} {R : G → ℕ} (hS : S.ncard < total R)
    (henv : Envelope S R X) :
    total (restore X R) = (core X S).ncard + Nat.card X ∨
    total (restore X R) = (core X S).ncard + 2 * Nat.card X := by
  have h1 := invariant_dvd X _ (restore_invariant X R)
  have h2 := card_dvd_ncard_core X S
  have h3 := ncard_le_ncard (core_subset X S)
  have h4 := restore_total_ge X R
  have ha := Nat.le_of_dvd (show 0 < total (restore X R) - (core X S).ncard by omega)
    (Nat.dvd_sub h1 h2)
  have hb := Nat.dvd_add h2 (dvd_refl (Nat.card X))
  unfold Envelope at henv
  by_cases he : total (restore X R) = (core X S).ncard + Nat.card X
  · exact Or.inl he
  right
  by_contra h
  exact no_gap_between_multiples hb h1 (by omega) (by omega)

variable [Finite E]

theorem Bad.residue (hb : Bad M W) (hX : Actual M W X) :
    total (restore X (profile M W)) = (core X (sums M W)).ncard + Nat.card X ∨
    total (restore X (profile M W)) = (core X (sums M W)).ncard + 2 * Nat.card X :=
  local_residue (by have := hb.total_excess; omega) (hb.envelope hX)

theorem Bad.high_exact (hb : Bad M W) (hX : Actual M W X)
    (hs : Nat.card X ≤ partialMass (sums M W) X + 2) :
    total (restore X (profile M W)) = (core X (sums M W)).ncard + 2 * Nat.card X := by
  have hm := hb.total_excess
  have h := partial_add_core X (sums M W)
  have hr := restore_total_ge X (profile M W)
  exact (hb.residue hX).resolve_left (by omega)

omit [Finite E] in
theorem Bad.completed_gap (_hb : Bad M W) {T : Set G} (hT : X ≤ periods T)
    (ht : T.ncard < total (restore X (profile M W))) (J : AddSubgroup G) :
    (core J T).ncard + Nat.card (X ⊔ J : AddSubgroup G) ≤
      total (restore J (restore X (profile M W))) := by
  have hd := card_dvd_of_periods (X ⊔ J) (core J T)
    (sup_le (core_preserves_periods X J T hT) (le_periods_core _ _))
  have he := invariant_dvd (X ⊔ J) _
    (invariant_sup X J _ (invariant_restore X J _ (restore_invariant X (profile M W)))
      (restore_invariant J _))
  have hlo := ncard_le_ncard (core_subset J T)
  have hhi := restore_total_ge J (restore X (profile M W))
  by_contra h
  exact no_gap_between_multiples hd he (by omega) (by omega)

end SS3
