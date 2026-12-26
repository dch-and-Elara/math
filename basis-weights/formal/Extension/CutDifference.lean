import Extension.TreeCounts

open Set Journal.Weights

namespace SS3

variable {E V G : Type*} [AddCommGroup G]

/-- Edge indices with one endpoint on each side of the cut. -/
def cutEdges (a b : E → V) (U : Set V) : Set E :=
  {e | (a e ∈ U ∧ b e ∉ U) ∨ (b e ∈ U ∧ a e ∉ U)}

private theorem differenceGroup_le_iff_in_coset (P : Set G) (L : AddSubgroup G) :
    differenceGroup P ≤ L ↔ ∃ g : G ⧸ L, ∀ x ∈ P, QuotientAddGroup.mk' L x = g := by
  constructor
  · intro h
    by_cases hp : P.Nonempty
    · obtain ⟨y, hy⟩ := hp
      refine ⟨QuotientAddGroup.mk' L y, fun x hx => QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
      exact h (AddSubgroup.subset_closure ⟨x, hx, y, hy, rfl⟩)
    · exact ⟨0, fun x hx => (hp ⟨x, hx⟩).elim⟩
  · rintro ⟨g, hg⟩
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact QuotientAddGroup.eq_iff_sub_mem.mp ((hg x hx).trans (hg y hy).symm)

/-- With one weight per edge and budget zero, the cut margin is equivalent
to the weights across each nontrivial cut generating the group by differences. -/
theorem CutMargin.zero_singleton_iff_differenceGroup [Finite E] [Finite G]
    (a b : E → V) (w : E → G) :
    CutMargin a b (fun e => {w e}) 0 ↔
      ∀ (U : Set V), U.Nonempty → Uᶜ.Nonempty →
        differenceGroup (w '' cutEdges a b U) = ⊤ := by
  constructor
  · intro hm U hU hUc
    by_contra hproper
    have : Finite (AddSubgroup G) :=
      Finite.of_injective (fun L : AddSubgroup G => (L : Set G)) SetLike.coe_injective
    obtain ⟨L, hL, hle⟩ :=
      (eq_top_or_exists_le_coatom (differenceGroup (w '' cutEdges a b U))).resolve_left hproper
    obtain ⟨g, hg⟩ := (differenceGroup_le_iff_in_coset _ L).mp hle
    obtain ⟨e, hcut, x, hx, hne⟩ := (Set.ncard_pos (Set.toFinite _)).mp (hm L hL g U hU hUc)
    have hxw := Set.mem_singleton_iff.mp hx
    exact hne (hxw.symm ▸ hg (w e) (Set.mem_image_of_mem w hcut))
  · intro h L hL g U hU hUc
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    by_contra hn
    have hall : ∀ x ∈ w '' cutEdges a b U, QuotientAddGroup.mk' L x = g := by
      rintro _ ⟨e, he, rfl⟩
      by_contra hne
      exact hn ⟨e, he, w e, mem_singleton _, hne⟩
    have hle := (differenceGroup_le_iff_in_coset _ L).mpr ⟨g, hall⟩
    rw [h U hU hUc] at hle
    exact hL.1 (top_le_iff.mp hle)

end SS3
