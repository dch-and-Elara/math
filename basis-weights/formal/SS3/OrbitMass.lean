import SS3.OnePartial

open Set

namespace SS3

variable {G : Type*} [AddCommGroup G]

/-- The quotient classes represented by the points outside the core. -/
def partRows (S : Set G) (X : AddSubgroup G) : Set (G ⧸ X) :=
  QuotientAddGroup.mk' X '' (S \ core X S)

theorem partRows_ncard_le_partialMass [Finite G] (S : Set G) (X : AddSubgroup G) :
    (partRows S X).ncard ≤ partialMass S X :=
  Set.ncard_image_le (Set.toFinite _)

/-- Each partial row contains at most one less than a full coset's worth of points. -/
theorem partialMass_le_partRows_ncard_mul [Finite G] (S : Set G) (X : AddSubgroup G) :
    partialMass S X ≤ (partRows S X).ncard * (Nat.card X - 1) := by
  classical
  let P := S \ core X S
  let q := QuotientAddGroup.mk' X
  let hP : P.Finite := Set.toFinite P
  let hR : (partRows S X).Finite := Set.toFinite _
  let A := hP.toFinset
  let R := hR.toFinset
  have hMaps : (A : Set G).MapsTo q R := by
    intro a ha
    exact hR.mem_toFinset.mpr ⟨a, hP.mem_toFinset.mp ha, rfl⟩
  have hFibre (r : G ⧸ X) (hr : r ∈ R) :
      (A.filter fun a => q a = r).card ≤ Nat.card X - 1 := by
    obtain ⟨z, hz, hzr⟩ : ∃ z ∈ P, q z = r := hR.mem_toFinset.mp hr
    let C := A.filter fun a => q a = r
    change C.card ≤ Nat.card X - 1
    have hSub : (C : Set G) ⊆ orbit X z := by
      intro a ha
      have hqa : q a = r := (Finset.mem_filter.mp ha).2
      exact mem_orbit_iff_quotient_eq.mpr (hqa.trans hzr.symm)
    have hNot : ¬ orbit X z ⊆ (C : Set G) := by
      intro hFull
      apply hz.2
      apply mem_core_iff_orbit_subset.mpr
      intro a ha
      exact (hP.mem_toFinset.mp (Finset.mem_filter.mp (hFull ha)).1).1
    have hLt := Set.ncard_lt_ncard (ssubset_of_subset_not_subset hSub hNot) (Set.toFinite _)
    rw [Set.ncard_coe_finset, ncard_orbit] at hLt
    omega
  change P.ncard ≤ (partRows S X).ncard * (Nat.card X - 1)
  rw [Set.ncard_eq_toFinset_card _ hP, Set.ncard_eq_toFinset_card _ hR]
  calc
    A.card = ∑ r ∈ R, (A.filter fun a => q a = r).card :=
      Finset.card_eq_sum_card_fiberwise hMaps
    _ ≤ ∑ _r ∈ R, (Nat.card X - 1) := Finset.sum_le_sum hFibre
    _ = R.card * (Nat.card X - 1) := by simp

theorem exists_partial_orbit_of_partRows_ncard_eq_one (S : Set G) (X : AddSubgroup G)
    (h : (partRows S X).ncard = 1) :
    ∃ z ∈ S \ core X S, S \ core X S ⊆ orbit X z := by
  obtain ⟨r, hr⟩ := Set.ncard_eq_one.mp h
  have hrMem : r ∈ partRows S X := hr.symm ▸ Set.mem_singleton r
  obtain ⟨z, hz, hzr⟩ := hrMem
  refine ⟨z, hz, ?_⟩
  intro z' hz'
  have hz'Row : QuotientAddGroup.mk' X z' ∈ partRows S X := ⟨z', hz', rfl⟩
  rw [hr] at hz'Row
  exact mem_orbit_iff_quotient_eq.mpr ((Set.mem_singleton_iff.mp hz'Row).trans hzr.symm)

/-- When the row count equals the partial mass, no row contains two distinct partial points. -/
theorem eq_of_same_partRow [Finite G] (S : Set G) (X : AddSubgroup G)
    (h : (partRows S X).ncard = partialMass S X) {z z' : G}
    (hz : z ∈ S \ core X S) (hz' : z' ∈ S \ core X S) (hd : z' - z ∈ X) : z = z' := by
  have hinj : Set.InjOn (QuotientAddGroup.mk' X) (S \ core X S) :=
    Set.injOn_of_ncard_image_eq h (Set.toFinite _)
  exact hinj hz hz' (mem_orbit_iff_quotient_eq.mp (mem_orbit.mpr hd)).symm

end SS3
