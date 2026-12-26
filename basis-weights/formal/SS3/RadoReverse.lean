import SS3.Rado

open Set Journal.Weights

namespace SS3

variable {E G : Type*} [Finite E] [AddCommGroup G]

/-- A basis sum in rank three is exactly a sum of three labels whose fibres
satisfy all seven Rado rank bounds. The labels may coincide. -/
theorem mem_sums_iff_exists_fibre_ranks {M : Matroid E} (hr : rank M = 3)
    {W : E → Set G} {s : G} :
    s ∈ sums M W ↔ ∃ x y z : G, x + y + z = s ∧
      1 ≤ rk M (fibre W x) ∧ 1 ≤ rk M (fibre W y) ∧ 1 ≤ rk M (fibre W z) ∧
      2 ≤ rk M (fibre W x ∪ fibre W y) ∧ 2 ≤ rk M (fibre W x ∪ fibre W z) ∧
      2 ≤ rk M (fibre W y ∪ fibre W z) ∧
      3 ≤ rk M ((fibre W x ∪ fibre W y) ∪ fibre W z) := by
  classical
  constructor
  · intro hs
    obtain ⟨B, hbase, f, hf, hsum⟩ := hs
    have hcard : B.card = 3 := by
      have h := congrArg ENat.toNat hbase.encard_eq_eRank
      rw [encard_coe_eq_coe_finsetCard, ENat.toNat_natCast] at h
      exact h.trans hr
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have htriple : M.IsBase ({a, b, c} : Set E) := by simpa using hbase
    have ha : a ∈ fibre W (f a) := hf a (by simp)
    have hb : b ∈ fibre W (f b) := hf b (by simp)
    have hc : c ∈ fibre W (f c) := hf c (by simp)
    have lower {I X : Set E} {n : ℕ} (hIX : I ⊆ X) (hI : I ⊆ {a, b, c})
        (hn : I.encard.toNat = n) : n ≤ rk M X := by
      rw [← hn]
      exact ENat.toNat_le_toNat ((htriple.indep.subset hI).encard_le_eRk_of_subset hIX)
        (M.isRkFinite_set X).eRk_lt_top.ne
    refine ⟨f a, f b, f c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton, ← add_assoc] at hsum
    · exact lower (singleton_subset_iff.mpr ha) (by simp) (by simp)
    · exact lower (singleton_subset_iff.mpr hb) (by simp) (by simp)
    · exact lower (singleton_subset_iff.mpr hc) (by simp) (by simp)
    · exact lower (pair_subset (Or.inl ha) (Or.inr hb)) (by simp [pair_subset_iff])
        (by simp [encard_pair hab])
    · exact lower (pair_subset (Or.inl ha) (Or.inr hc)) (by simp [pair_subset_iff])
        (by simp [encard_pair hac])
    · exact lower (pair_subset (Or.inl hb) (Or.inr hc)) (by simp)
        (by simp [encard_pair hbc])
    · refine lower (insert_subset (Or.inl (Or.inl ha))
        (pair_subset (Or.inl (Or.inr hb)) (Or.inr hc))) Subset.rfl ?_
      rw [htriple.encard_eq_eRank]
      exact hr
  · rintro ⟨x, y, z, rfl, hx, hy, hz, hxy, hxz, hyz, hxyz⟩
    exact add_add_mem_sums_of_fibre_ranks hr hx hy hz hxy hxz hyz hxyz

/-- If a labelled triple's sum is missing, some singleton, pair, or triple
of its fibres has rank strictly below the corresponding Hall bound. -/
theorem fibre_rank_failure_of_add_add_not_mem_sums {M : Matroid E} (hr : rank M = 3)
    {W : E → Set G} {x y z : G} (h : x + y + z ∉ sums M W) :
    rk M (fibre W x) < 1 ∨ rk M (fibre W y) < 1 ∨ rk M (fibre W z) < 1 ∨
      rk M (fibre W x ∪ fibre W y) < 2 ∨ rk M (fibre W x ∪ fibre W z) < 2 ∨
      rk M (fibre W y ∪ fibre W z) < 2 ∨
      rk M ((fibre W x ∪ fibre W y) ∪ fibre W z) < 3 := by
  by_contra! hall
  obtain ⟨hx, hy, hz, hxy, hxz, hyz, hxyz⟩ := hall
  exact h (add_add_mem_sums_of_fibre_ranks hr hx hy hz hxy hxz hyz hxyz)

end SS3
