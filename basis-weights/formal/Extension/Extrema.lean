import Extension.Profile

open Set Matroid

namespace SS3

variable {E G : Type*}

/-- Counts of the label `g` attained by actual labeled bases of `M`.
The labeling is constrained on the chosen basis. -/
def basisLabelCounts (M : Matroid E) (W : E → Set G) (g : G) : Set ℕ :=
  {n | ∃ (B : Set E), M.IsBase B ∧ ∃ f : E → G,
    (∀ e ∈ B, f e ∈ W e) ∧ {e ∈ B | f e = g}.ncard = n}

private def labelEligible (W : E → Set G) (P : Set G) : Set E :=
  {e | ∃ a ∈ W e, a ∈ P}

private theorem labelHits_le_rank {M : Matroid E} [M.Finite] {W : E → Set G}
    (P : Set G) {B : Set E} (hB : M.IsBase B) {f : E → G}
    (hf : ∀ e ∈ B, f e ∈ W e) :
    (B ∩ f ⁻¹' P).ncard ≤ rk M (labelEligible W P) := by
  have hind : M.Indep (B ∩ f ⁻¹' P) := hB.indep.subset inter_subset_left
  have hsub : B ∩ f ⁻¹' P ⊆ labelEligible W P :=
    fun e he => ⟨f e, hf e he.1, he.2⟩
  exact ENat.toNat_le_toNat (hind.encard_le_eRk_of_subset hsub)
    (M.isRkFinite_set _).eRk_lt_top.ne

private theorem exists_labelHits_eq_rank (M : Matroid E) [M.Finite] (W : E → Set G)
    (hv : Valid W) (P : Set G) :
    ∃ (B : Set E), M.IsBase B ∧ ∃ f : E → G, (∀ e ∈ B, f e ∈ W e) ∧
      (B ∩ f ⁻¹' P).ncard = rk M (labelEligible W P) := by
  classical
  obtain ⟨I, hI⟩ := M.exists_isBasis' (labelEligible W P)
  obtain ⟨B, hB, hIB⟩ := hI.indep.exists_isBase_superset
  have hlabel (e : E) (he : e ∈ I) : ∃ a ∈ W e, a ∈ P := hI.subset he
  let f (e : E) : G := if he : e ∈ I then (hlabel e he).choose else (hv e).choose
  have hf (e : E) (he : e ∈ B) : f e ∈ W e := by
    by_cases hi : e ∈ I
    · simpa [f, hi] using (hlabel e hi).choose_spec.1
    · simpa [f, hi] using (hv e).choose_spec
  refine ⟨B, hB, f, hf, (labelHits_le_rank P hB hf).antisymm ?_⟩
  have hsub : I ⊆ B ∩ f ⁻¹' P := by
    intro e he
    refine ⟨hIB he, ?_⟩
    simpa [f, he] using (hlabel e he).choose_spec.2
  have hr : rk M (labelEligible W P) = I.ncard := congrArg ENat.toNat hI.eRk_eq_encard
  rw [hr]
  exact Set.ncard_le_ncard hsub (M.ground_finite.subset (inter_subset_left.trans hB.subset_ground))

private theorem labelCount_add_compl {M : Matroid E} [M.Finite] {B : Set E}
    (hB : M.IsBase B) (f : E → G) (g : G) :
    {e ∈ B | f e = g}.ncard + (B ∩ f ⁻¹' ({g} : Set G)ᶜ).ncard = rank M := by
  have hc : B ∩ f ⁻¹' ({g} : Set G)ᶜ = B \ {e ∈ B | f e = g} := by
    ext e
    change (e ∈ B ∧ ¬ f e = g) ↔ (e ∈ B ∧ ¬ (e ∈ B ∧ f e = g))
    tauto
  have hsub : {e ∈ B | f e = g} ⊆ B := fun _ he => he.1
  rw [hc, add_comm, Set.ncard_sdiff_add_ncard_of_subset hsub
    (M.ground_finite.subset hB.subset_ground)]
  exact congrArg ENat.toNat hB.encard_eq_eRank

/-- The largest possible count is the rank of the elements admitting `g`. -/
theorem isGreatest_basisLabelCounts (M : Matroid E) [M.Finite] (W : E → Set G)
    (hv : Valid W) (g : G) : IsGreatest (basisLabelCounts M W g) (rk M (fibre W g)) := by
  have hP : labelEligible W ({g} : Set G) = fibre W g := by
    ext e
    simp [labelEligible, fibre]
  constructor
  · obtain ⟨B, hB, f, hf, hcount⟩ := exists_labelHits_eq_rank M W hv ({g} : Set G)
    rw [hP] at hcount
    exact ⟨B, hB, f, hf, hcount⟩
  · rintro n ⟨B, hB, f, hf, rfl⟩
    have h := labelHits_le_rank ({g} : Set G) hB hf
    rw [hP] at h
    exact h

/-- The smallest possible count is the rank lost when only labels other than
`g` are allowed. -/
theorem isLeast_basisLabelCounts (M : Matroid E) [M.Finite] (W : E → Set G)
    (hv : Valid W) (g : G) : IsLeast (basisLabelCounts M W g) (mandatory M W g) := by
  let P := ({g} : Set G)ᶜ
  have hm : mandatory M W g = rank M - rk M (labelEligible W P) := rfl
  constructor
  · obtain ⟨B, hB, f, hf, hcount⟩ := exists_labelHits_eq_rank M W hv P
    refine ⟨B, hB, f, hf, ?_⟩
    have h := labelCount_add_compl hB f g
    change {e ∈ B | f e = g}.ncard + (B ∩ f ⁻¹' P).ncard = rank M at h
    rw [hcount] at h
    rw [hm]
    omega
  · rintro n ⟨B, hB, f, hf, rfl⟩
    have h := labelCount_add_compl hB f g
    change {e ∈ B | f e = g}.ncard + (B ∩ f ⁻¹' P).ncard = rank M at h
    have hu := labelHits_le_rank P hB hf
    change mandatory M W g ≤ {e ∈ B | f e = g}.ncard
    rw [hm]
    omega

end SS3
