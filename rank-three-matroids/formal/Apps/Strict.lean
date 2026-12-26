import Apps.Shape

open Set Journal.Weights

namespace SS3

variable {G E : Type*} [AddCommGroup G]

/-- The two witness cosets share a nonzero period, so their union is a
proper subset of an aperiodic set containing them. -/
theorem TwoCosets.strict_size [Finite G] {S : Set G} (h : TwoCosets S) (ha : Aperiodic S) :
    ∃ X J : AddSubgroup G, 1 < Nat.card X ∧ ¬ X ≤ J ∧ ¬ J ≤ X ∧
      Nat.card (X ⊔ J : AddSubgroup G) + Nat.card X < S.ncard := by
  obtain ⟨X, J, R, g, y, hx, hXJ, hJX, hXR, hR, hg, hy, hd⟩ := h
  let U := orbit (X ⊔ J) g ∪ orbit R y
  have hsub : U ⊆ S := union_subset hg hy
  have hperiod : R ≤ periods U := by
    intro t ht
    apply mem_periods.mpr
    intro z
    change (z + t ∈ orbit (X ⊔ J) g ∨ z + t ∈ orbit R y) ↔
      (z ∈ orbit (X ⊔ J) g ∨ z ∈ orbit R y)
    rw [mem_periods.mp (le_periods_orbit (X ⊔ J) g (hR ht)) z,
      mem_periods.mp (le_periods_orbit R y ht) z]
  have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (hx.trans_le hXR)
  obtain ⟨t, ht⟩ := exists_ne (0 : R)
  have hproper : U ⊂ S := by
    apply ssubset_of_subset_not_subset hsub
    intro hrev
    have heq := hsub.antisymm hrev
    have htS : (t : G) ∈ periods S := heq ▸ hperiod t.property
    exact ht (Subtype.ext (ha t htS))
  have hcard := ncard_lt_ncard hproper
  change (orbit (X ⊔ J) g ∪ orbit R y).ncard < S.ncard at hcard
  rw [ncard_union_eq hd, ncard_orbit, ncard_orbit] at hcard
  exact ⟨X, J, hx, hXJ, hJX, (Nat.add_le_add_left hXR _).trans_lt hcard⟩

theorem strict_obstruction_size [Finite G] [Finite E] {M : Matroid E} {W : E → Set G}
    (hv : Valid W) (hf : ¬ Bound M W) :
    ∃ X J : AddSubgroup (G ⧸ periods (sums M W)),
      1 < Nat.card X ∧ ¬ X ≤ J ∧ ¬ J ≤ X ∧
      Nat.card (X ⊔ J : AddSubgroup (G ⧸ periods (sums M W))) + Nat.card X <
        effectiveCount M W := by
  have ha := projected_aperiodic M W
  rw [sums_project] at ha
  exact (obstruction_of_failure hv hf).strict_size ha

end SS3
