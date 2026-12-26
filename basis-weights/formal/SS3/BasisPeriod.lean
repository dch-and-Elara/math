import SS3.Cover

open Set Journal.Weights
open scoped Matroid Pointwise

namespace SS3

variable {E G : Type*} [AddCommGroup G]

/-- Each element of a realizing base supplies a full period coset through its sum. -/
theorem mem_core_of_basis_sum {M : Matroid E} {W : E → Set G} {B : Finset E}
    (hB : M.IsBase (B : Set E)) {f : E → G} (hf : ∀ e ∈ B, f e ∈ W e)
    {z : G} (hsum : ∑ e ∈ B, f e = z) {e : E} (heB : e ∈ B) :
    z ∈ core (periods (W e)) (sums M W) := by
  have he : M.IsNonloop e := hB.indep.isNonloop_of_mem heB
  have hthrough := (mem_through_sums_iff M W e he z).2 ⟨B, hB, heB, f, hf, hsum⟩
  obtain ⟨w, hw, c, hc, rfl⟩ := Set.mem_add.1 hthrough
  intro a ha
  rw [add_right_comm w c a]
  exact through_subset_sums M W e he (Set.add_mem_add ((mem_periods.1 ha w).2 hw) hc)

/-- A covering local period can be chosen from a base realizing the specified sum,
all of whose elements give cores containing that sum. -/
theorem Bad.every_sum_covered_by_basis {M : Matroid E} {W : E → Set G} (hb : Bad M W)
    {z : G} (hz : z ∈ sums M W) :
    ∃ J : AddSubgroup G, Actual M W J ∧ z ∈ core J (sums M W) ∧
      ∃ (B : Finset E) (f : E → G), M.IsBase (B : Set E) ∧
        (∀ e ∈ B, f e ∈ W e) ∧ (∑ e ∈ B, f e = z) ∧
        (B : Set E) ⊆ {e | z ∈ core (periods (W e)) (sums M W)} ∧
        ∃ e ∈ B, periods (W e) = J := by
  have : M.RankPos := (Matroid.rankPos_iff M).2 fun hEmpty => by
    have hr := hb.rank_eq
    simp [rank, ← hEmpty.encard_eq_eRank] at hr
  obtain ⟨B, hB, f, hf, hsum⟩ := hz
  obtain ⟨e, heB⟩ := hB.nonempty
  have he := hB.indep.isNonloop_of_mem heB
  have hcover : ∀ b ∈ B, z ∈ core (periods (W b)) (sums M W) :=
    fun _ hbB => mem_core_of_basis_sum hB hf hsum hbB
  exact ⟨periods (W e), ⟨e, he, rfl⟩, hcover e heB, B, f, hB, hf, hsum,
    fun _ hbB => hcover _ hbB, e, heB, rfl⟩

variable [Finite G]

/-- A nonzero shift has a witness that excludes the shift from every local
period on every base realizing that witness. -/
theorem Bad.exists_escape_basis {M : Matroid E} {W : E → Set G} (hb : Bad M W)
    {a : G} (ha : a ≠ 0) :
    ∃ z ∈ sums M W, z + a ∉ sums M W ∧
      ∀ (B : Finset E), M.IsBase (B : Set E) →
        (∃ f : E → G, (∀ e ∈ B, f e ∈ W e) ∧ ∑ e ∈ B, f e = z) →
        ∀ e ∈ B, a ∉ periods (W e) ∧ z ∈ core (periods (W e)) (sums M W) := by
  classical
  have hescape : ∃ z ∈ sums M W, z + a ∉ sums M W := by
    by_contra hnone
    apply ha (hb.aper a ?_)
    apply mem_periods_of_translate_subset (Set.toFinite _)
    intro z hz
    by_contra hza
    exact hnone ⟨z, hz, hza⟩
  obtain ⟨z, hz, hza⟩ := hescape
  refine ⟨z, hz, hza, fun B hB ⟨f, hf, hsum⟩ e heB => ?_⟩
  have hcore := mem_core_of_basis_sum hB hf hsum heB
  exact ⟨fun hap => hza (hcore a hap), hcore⟩

theorem Bad.exists_basis_avoiding_period {M : Matroid E} {W : E → Set G} (hb : Bad M W)
    {a : G} (ha : a ≠ 0) :
    ∃ B : Finset E, M.IsBase (B : Set E) ∧ (B : Set E) ⊆ {e | a ∉ periods (W e)} := by
  obtain ⟨z, hz, _, hall⟩ := hb.exists_escape_basis ha
  obtain ⟨B, hB, f, hf, hsum⟩ := hz
  exact ⟨B, hB, fun e heB => (hall B hB ⟨f, hf, hsum⟩ e heB).1⟩

end SS3
