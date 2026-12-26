import SS3.Grid

open Set

namespace SS3

variable {G : Type*} [AddCommGroup G]

private theorem core_gain_orbit_subset {S : Set G} {X L : AddSubgroup G}
    (hx : X ≤ L) {z : G} (hz : z ∈ core X S) (hn : z ∉ core L S) :
    orbit X z ⊆ core X S \ core L S := by
  intro u hu
  refine ⟨orbit_subset_of_periods (le_periods_core X S) hz hu, fun huL => hn ?_⟩
  have hu' : u ∈ orbit L z := mem_orbit.mpr (hx (mem_orbit.mp hu))
  apply mem_core_iff_orbit_subset.mpr
  rw [← orbit_eq_of_mem hu']
  exact mem_core_iff_orbit_subset.mp huL

variable [Finite G]

private theorem core_gain_add_ncard {S U : Set G} {X L : AddSubgroup G}
    (hx : X ≤ L) (hU : U ⊆ core X S \ core L S) :
    (core L S).ncard + U.ncard ≤ (core X S).ncard := by
  have hd : Disjoint (core L S) U :=
    disjoint_left.mpr fun u hu huU => (hU huU).2 hu
  rw [← ncard_union_eq hd]
  exact ncard_le_ncard (union_subset (core_antitone S hx) (fun _ hu => (hU hu).1))

/-- A point in the smaller subgroup's core outside the larger subgroup's
core contributes a full extra coset of the smaller subgroup. -/
theorem larger_core_card {S : Set G} {X L : AddSubgroup G}
    (hx : X ≤ L) {z : G} (hz : z ∈ core X S) (hn : z ∉ core L S) :
    (core L S).ncard + Nat.card X ≤ (core X S).ncard := by
  rw [← ncard_orbit X z]
  exact core_gain_add_ncard hx (core_gain_orbit_subset hx hz hn)

/-- Two points in distinct larger cosets contribute two disjoint smaller
cosets outside the larger subgroup's core. -/
theorem larger_core_card_two {S : Set G} {X L : AddSubgroup G}
    (hx : X ≤ L) {z z' : G} (hz : z ∈ core X S \ core L S)
    (hz' : z' ∈ core X S \ core L S) (hd : z - z' ∉ L) :
    (core L S).ncard + 2 * Nat.card X ≤ (core X S).ncard := by
  have hdis : Disjoint (orbit X z) (orbit X z') := by
    refine disjoint_left.mpr fun u hu hu' => hd (hx (mem_orbit.mp ?_))
    rw [← orbit_eq_of_mem hu', orbit_eq_of_mem hu]
    exact mem_orbit_self X z
  have h := core_gain_add_ncard hx
    (union_subset (core_gain_orbit_subset hx hz.1 hz.2)
      (core_gain_orbit_subset hx hz'.1 hz'.2))
  rwa [ncard_union_eq hdis, ncard_orbit, ncard_orbit, ← two_mul] at h

/-- Two such cosets fit into the partial mass, up to one overlapping
coset of the intersection subgroup. -/
theorem core_pair_union_lower {S : Set G} {X Y L : AddSubgroup G}
    (hx : X ≤ L) (hy : Y ≤ L) {z t : G}
    (hz : z ∈ core X S) (hn : z ∉ core L S)
    (ht : t ∈ core Y S) (hp : t ∉ core L S) :
    Nat.card X + Nat.card Y ≤ partialMass S L + Nat.card (X ⊓ Y : AddSubgroup G) := by
  have hxSub := core_gain_orbit_subset hx hz hn
  have hySub := core_gain_orbit_subset hy ht hp
  have hUnion : orbit X z ∪ orbit Y t ⊆ S \ core L S :=
    union_subset
      (fun _ hu => ⟨core_subset X S (hxSub hu).1, (hxSub hu).2⟩)
      (fun _ hu => ⟨core_subset Y S (hySub hu).1, (hySub hu).2⟩)
  have hInter : (orbit X z ∩ orbit Y t).ncard ≤ Nat.card (X ⊓ Y : AddSubgroup G) := by
    by_cases h : (orbit X z ∩ orbit Y t).Nonempty
    · obtain ⟨u, huX, huY⟩ := h
      have heq : orbit X z ∩ orbit Y t = orbit (X ⊓ Y) u := by
        rw [← orbit_eq_of_mem huX, ← orbit_eq_of_mem huY]
        ext a
        rfl
      rw [heq, ncard_orbit]
    · rw [not_nonempty_iff_eq_empty.mp h, ncard_empty]
      exact Nat.zero_le _
  rw [← ncard_orbit X z, ← ncard_orbit Y t, ← ncard_union_add_ncard_inter]
  exact Nat.add_le_add (ncard_le_ncard hUnion) hInter

end SS3
