import SS3.Count
import SS3.Model

open Set Journal.Weights
open scoped Pointwise

namespace SS3

variable {G : Type*} [AddCommGroup G]

/-- The coset of `X` containing `x`. -/
def orbit (X : AddSubgroup G) (x : G) : Set G :=
  {y | y - x ∈ X}

@[simp] theorem mem_orbit {X : AddSubgroup G} {x y : G} :
    y ∈ orbit X x ↔ y - x ∈ X :=
  Iff.rfl

@[simp] theorem mem_orbit_self (X : AddSubgroup G) (x : G) :
    x ∈ orbit X x := by
  simp

theorem orbit_eq_leftCoset (X : AddSubgroup G) (x : G) :
    orbit X x = x +ᵥ (X : Set G) := by
  ext y
  rw [mem_orbit, mem_leftAddCoset_iff, SetLike.mem_coe, sub_eq_add_neg, add_comm y (-x)]

theorem mem_orbit_iff_quotient_eq {X : AddSubgroup G} {x y : G} :
    y ∈ orbit X x ↔ QuotientAddGroup.mk' X y = QuotientAddGroup.mk' X x := by
  change y - x ∈ X ↔ (y : G ⧸ X) = (x : G ⧸ X)
  rw [eq_comm, QuotientAddGroup.eq, sub_eq_add_neg, add_comm y (-x)]

theorem orbit_eq_of_mem {X : AddSubgroup G} {x y : G} (hy : y ∈ orbit X x) :
    orbit X y = orbit X x := by
  ext z
  simp only [mem_orbit_iff_quotient_eq, mem_orbit_iff_quotient_eq.mp hy]

theorem ncard_orbit (X : AddSubgroup G) (x : G) :
    (orbit X x).ncard = Nat.card X := by
  rw [orbit_eq_leftCoset, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (AddSubgroup.leftCosetEquivAddSubgroup (s := X) x)

theorem le_periods_orbit (X : AddSubgroup G) (x : G) :
    X ≤ periods (orbit X x) := by
  intro h hh
  apply mem_periods.mpr
  intro y
  simp only [mem_orbit_iff_quotient_eq, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk_add_of_mem y hh]

theorem mem_core_iff_orbit_subset {X : AddSubgroup G} {S : Set G} {x : G} :
    x ∈ core X S ↔ orbit X x ⊆ S := by
  constructor
  · intro hx y hy
    simpa only [add_sub_cancel] using hx (y - x) hy
  · intro hx h hh
    exact hx (by simpa only [mem_orbit, add_sub_cancel_left] using hh)

/-- Filling the holes of the one partially occupied coset makes the set invariant. -/
theorem le_periods_union_orbit_sdiff (S : Set G) (X : AddSubgroup G) (z : G)
    (hpartial : S \ core X S ⊆ orbit X z) :
    X ≤ periods (S ∪ (orbit X z \ S)) := by
  have hUnion : S ∪ (orbit X z \ S) = core X S ∪ orbit X z := by
    rw [union_sdiff_self]
    exact Set.Subset.antisymm
      (union_subset (sdiff_subset_iff.mp hpartial) subset_union_right)
      (union_subset_union (core_subset X S) Subset.rfl)
  rw [hUnion]
  intro h hh
  apply mem_periods.mpr
  intro y
  exact or_congr (mem_periods.mp (le_periods_core X S hh) y)
    (mem_periods.mp (le_periods_orbit X z hh) y)

/-- The occupied points and the holes of the partially occupied coset account for its size. -/
theorem partialMass_add_ncard_orbit_sdiff [Finite G] (S : Set G) (X : AddSubgroup G) (z : G)
    (hpartial : S \ core X S ⊆ orbit X z) (hz : z ∉ core X S) :
    partialMass S X + (orbit X z \ S).ncard = Nat.card X := by
  have hPartialEq : S \ core X S = orbit X z ∩ S := by
    refine Set.Subset.antisymm (fun _ hy => ⟨hpartial hy, hy.1⟩) ?_
    intro y hy
    refine ⟨hy.2, fun hc => hz (mem_core_iff_orbit_subset.mpr ?_)⟩
    rw [← orbit_eq_of_mem hy.1]
    exact mem_core_iff_orbit_subset.mp hc
  rw [partialMass, hPartialEq, Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _),
    ncard_orbit]

/-- A single hole can be filled by inserting its unique point. -/
theorem exists_insert_of_ncard_orbit_sdiff_eq_one (S : Set G) (X : AddSubgroup G) (z : G)
    (hpartial : S \ core X S ⊆ orbit X z) (hF : (orbit X z \ S).ncard = 1) :
    ∃ y ∉ S, X ≤ periods (insert y S) ∧ y - z ∈ X := by
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hF
  have hymem : y ∈ orbit X z \ S := hy.symm ▸ Set.mem_singleton y
  refine ⟨y, hymem.2, ?_, hymem.1⟩
  simpa only [hy, Set.union_singleton] using le_periods_union_orbit_sdiff S X z hpartial

end SS3
