import SS3.Dip

namespace SS3

variable {E G : Type*} [AddCommGroup G] [Finite G] [Finite E]
variable {M : Matroid E} {W : E → Set G} {L P : AddSubgroup G}

/-- Every realized subgroup has a distinct realized subgroup. -/
theorem LeastLow.exists_realized_ne (hl : LeastLow M W L) (hb : Bad M W)
    (hp : Realized M W L P) :
    ∃ Q, Realized M W L Q ∧ P ≠ Q := by
  obtain ⟨Q, hQ, hPQ⟩ :=
    hl.exists_realized_missing hb (hp.1.ne_bot hb) (hp.1.le_low hb hl.1)
  exact ⟨Q, hQ, fun he => hPQ he.le⟩

/-- If every realized subgroup admits a dip, there are two dipping subgroups
with trivial intersection. -/
theorem LeastLow.only_two_if_all_dip (hl : LeastLow M W L) (hb : Bad M W)
    (h : ∀ P, Realized M W L P → ∃ a, Dip M W L P a) :
    ∃ P Q a b, Dip M W L P a ∧ Dip M W L Q b ∧ P ≠ Q ∧
      Nat.card (P ⊓ Q : AddSubgroup G) = 1 := by
  classical
  obtain ⟨P, _, hP, _, _⟩ := hl.two_realized hb
  have hex : ∃ n : ℕ, ∃ X : AddSubgroup G, Realized M W L X ∧ Nat.card X = n :=
    ⟨Nat.card P, P, hP, rfl⟩
  obtain ⟨X, hX, hCardX⟩ := Nat.find_spec hex
  have hMin (Y : AddSubgroup G) (hY : Realized M W L Y) : Nat.card X ≤ Nat.card Y := by
    rw [hCardX]
    exact Nat.find_min' hex ⟨Y, hY, rfl⟩
  obtain ⟨Q, hQ, hXQ⟩ := hl.exists_realized_ne hb hX
  obtain ⟨a, ha⟩ := h X hX
  obtain ⟨b, hbQ⟩ := h Q hQ
  refine ⟨X, Q, a, b, ha, hbQ, hXQ, ?_⟩
  apply (X ⊓ Q : AddSubgroup G).eq_bot_iff_card.mp
  by_contra hInf
  have hInfL : X ⊓ Q ≤ L := inf_le_left.trans (hX.1.le_low hb hl.1)
  obtain ⟨R, hR, hNot⟩ := hl.exists_realized_missing hb hInf hInfL
  have hXR : X ≠ R := fun he => hNot (he ▸ (inf_le_left : X ⊓ Q ≤ X))
  have hQR : Q ≠ R := fun he => hNot (he ▸ (inf_le_right : X ⊓ Q ≤ Q))
  obtain ⟨c, hc⟩ := h R hR
  exact Dip.no_third hb hl hX hbQ hc hXQ.symm hXR.symm hQR (hMin Q hQ) (hMin R hR)

end SS3
