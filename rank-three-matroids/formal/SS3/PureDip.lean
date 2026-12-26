import SS3.TypeIndicator
import SS3.Dip

namespace SS3

variable {E G : Type*} [AddCommGroup G] [Finite G]
variable {M : Matroid E} {W : E → Set G} {L P : AddSubgroup G}

local notation "R" => profile M W

private theorem restore_eq_on_orbit (H : AddSubgroup G) (T : G → ℕ) {x y : G}
    (hy : y ∈ orbit H x) : restore H T y = restore H T x := by
  simpa only [add_sub_cancel] using restore_invariant H T x (y - x) (mem_orbit.mp hy)

/-- A point below the row maximum in a pure row is a dip of its realized type. -/
theorem dip_of_pure (hb : Bad M W) (hl : LeastLow M W L) (hp : Realized M W L P)
    {x : G} (h : Pure M W L P x) (hd : profile M W x < restore L (profile M W) x) :
    Dip M W L P x := by
  have hPL := hp.1.le_low hb hl.1
  have hrow (y : G) (hy : y ∈ orbit P x) : y ∈ orbit L x :=
    mem_orbit.mpr (hPL (mem_orbit.mp hy))
  refine ⟨hp, ?_, ?_⟩
  · intro y hy
    rw [restore_eq_on_orbit P R hy, restore_eq_on_orbit L R (hrow y hy),
      h.restore_eq hb hPL]
    exact hd
  · intro Q hq hne y hy
    have hQL := hq.1.le_low hb hl.1
    have hsup := hp.1.sup_eq hq.1 hb hl hne
    apply le_antisymm
    · apply restore_le
      intro q hqQ
      exact (le_restore L R (y + q)).trans_eq (restore_invariant L R y q (hQL hqQ))
    · apply restore_le
      intro l hlL
      have hlPQ : l ∈ P ⊔ Q := by rwa [hsup]
      obtain ⟨p, hpP, q, hqQ, rfl⟩ := AddSubgroup.mem_sup.mp hlPQ
      have hyq : y + q ∈ orbit L x := by
        apply mem_orbit.mpr
        rw [add_sub_right_comm]
        exact L.add_mem (mem_orbit.mp (hrow y hy)) (hQL hqQ)
      calc
        R (y + (p + q)) = R ((y + q) + p) := by rw [add_comm p q, add_assoc]
        _ = R (y + q) := h.profile_eq hb hPL (y + q) hyq p hpP
        _ ≤ restore Q R y :=
          (le_restore Q R (y + q)).trans_eq (restore_invariant Q R y q hqQ)

/-- If a realized type has no dips, its pure rows are constant at their restored rank. -/
theorem high_on_pure (hb : Bad M W) (hl : LeastLow M W L) (hp : Realized M W L P)
    {x : G} (h : Pure M W L P x) (hn : ¬ ∃ a, Dip M W L P a) :
    ∀ y ∈ orbit L x, profile M W y = restore L (profile M W) x := by
  intro y hy
  have hyPure : Pure M W L P y := by
    intro z hz e he hw
    rw [orbit_eq_of_mem hy] at hz
    exact h z hz e he hw
  have heq : R y = restore L R y :=
    (le_restore L R y).antisymm (Nat.le_of_not_gt fun hlt =>
      hn ⟨y, dip_of_pure hb hl hp hyPure hlt⟩)
  exact heq.trans (restore_eq_on_orbit L R hy)

end SS3
