import SS3.Budget
import SS3.Cover
import SS3.Hole

namespace SS3

variable {E G : Type*} [AddCommGroup G]
variable {M : Matroid E} {W : E → Set G} {X J : AddSubgroup G}

/-- An actual period subgroup of least cardinality. -/
def Minimum (M : Matroid E) (W : E → Set G) (X : AddSubgroup G) : Prop :=
  Actual M W X ∧ ∀ J, Actual M W J → Nat.card X ≤ Nat.card J

theorem Bad.exists_minimum (hb : Bad M W) : ∃ X, Minimum M W X := by
  classical
  obtain ⟨J, hJ⟩ := exists_actual hb
  have hex : ∃ n : ℕ, ∃ K : AddSubgroup G, Actual M W K ∧ Nat.card K = n :=
    ⟨Nat.card J, J, hJ, rfl⟩
  obtain ⟨X, hX, hcard⟩ := Nat.find_spec hex
  refine ⟨X, hX, fun K hK => ?_⟩
  rw [hcard]
  exact Nat.find_min' hex ⟨K, hK, rfl⟩

theorem Minimum.incomparable [Finite G] (hX : Minimum M W X)
    (hJ : Actual M W J) (hn : ¬ X ≤ J) : ¬ J ≤ X := by
  intro hle
  have heq := AddSubgroup.eq_of_le_of_card_ge hle (hX.2 J hJ)
  exact hn heq.ge

theorem Minimum.exists_crossing [Finite E] [Finite G] (hb : Bad M W)
    (hX : Minimum M W X) : ∃ J, Actual M W J ∧ ¬ X ≤ J ∧ ¬ J ≤ X := by
  have hne : X ≠ ⊥ := fun hbot => (Nat.ne_of_gt (hb.order_gt_one hX.1))
    (X.eq_bot_iff_card.mp hbot)
  obtain ⟨J, hJ, hn⟩ := exists_actual_not_ge hb hne
  exact ⟨J, hJ, hn, hX.incomparable hJ hn⟩

/-- One nontrivial proper intersection suffices to make the order composite. -/
theorem composite_of_nontrivial_proper_meet [Finite G] (hn : ¬ X ≤ J)
    (hmeet : 1 < Nat.card (X ⊓ J : AddSubgroup G)) :
    1 < Nat.card X ∧ ¬ Nat.Prime (Nat.card X) :=
  ⟨hmeet.trans_le (AddSubgroup.card_le_of_le inf_le_left),
    fun hp => (Nat.ne_of_gt hmeet) (prime_meet_one X J hp hn)⟩

/-- If every crossing actual subgroup meets a minimum subgroup nontrivially,
then the minimum order is composite. -/
theorem Minimum.composite_of_nontrivial_crossing_meets [Finite E] [Finite G]
    (hb : Bad M W) (hX : Minimum M W X)
    (hmeet : ∀ J, Actual M W J → ¬ X ≤ J → ¬ J ≤ X →
      1 < Nat.card (X ⊓ J : AddSubgroup G)) :
    1 < Nat.card X ∧ ¬ Nat.Prime (Nat.card X) := by
  obtain ⟨J, hJ, hn, hn'⟩ := hX.exists_crossing hb
  exact composite_of_nontrivial_proper_meet hn (hmeet J hJ hn hn')

end SS3
