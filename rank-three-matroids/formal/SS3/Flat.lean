import SS3.Defs

open Set Journal.Weights
open scoped Classical

namespace SS3

variable {E G : Type*} [AddCommGroup G]

/-- In a saturated weighting, each fibre agrees with its closure on the ground set. -/
theorem saturated_closure (M : Matroid E) (W : E → Set G) (hs : Saturated M W)
    (e : E) (he : e ∈ M.E) (g : G) : e ∈ M.closure (fibre W g) ↔ g ∈ W e := by
  refine ⟨?_, fun hg ↦ M.mem_closure_of_mem' (X := fibre W g) hg he⟩
  intro hecl
  by_cases hg : g ∈ W e
  · exact hg
  let V (x : E) : Set G := if x = e then insert g (W x) else W x
  have hWV (x : E) : W x ⊆ V x := by
    by_cases hx : x = e <;> simp [V, hx, Set.subset_insert]
  suffices hVW : sums M V ⊆ sums M W by
    exact hs V hWV hVW e (by simp [V])
  rintro s ⟨B, hB, f, hf, hsum⟩
  have hother (y : E) (hy : y ∈ B) (hne : y ≠ e) : f y ∈ W y := by
    simpa [V, hne] using hf y hy
  by_cases hnew : e ∈ B ∧ f e = g
  · obtain ⟨heB, hfg⟩ := hnew
    -- A loop cannot enter this branch, since it lies in no basis.
    have heD : e ∉ M.closure ((B : Set E) \ {e}) :=
      hB.indep.notMem_closure_sdiff_of_mem heB
    have hspan : ¬ fibre W g ∩ M.E ⊆ M.closure ((B : Set E) \ {e}) := by
      intro h
      rw [← M.closure_inter_ground (fibre W g)] at hecl
      exact heD (M.closure_subset_closure_of_subset_closure h hecl)
    obtain ⟨x, ⟨hxg, hxE⟩, hxD⟩ := Set.not_subset.mp hspan
    have hxe : x ≠ e := fun h ↦ hg (h ▸ hxg)
    have hxB : x ∉ B := by
      intro hx
      exact hxD (M.mem_closure_of_mem' ⟨hx, hxe⟩ hxE)
    have hD : M.Indep ((B : Set E) \ {e}) := hB.indep.subset sdiff_subset
    have hswap := hB.exchange_isBase_of_indep hxB
      ((hD.insert_indep_iff).2 (Or.inl ⟨hxE, hxD⟩))
    let f' (y : E) : G := if y = x then g else f y
    have hxErase : x ∉ B.erase e := fun hx ↦ hxB (Finset.mem_of_mem_erase hx)
    have hrest : (∑ y ∈ B.erase e, f' y) = ∑ y ∈ B.erase e, f y := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyx : y ≠ x := fun h ↦ hxErase (h ▸ hy)
      simp [f', hyx]
    refine ⟨insert x (B.erase e), ?_, f', ?_, ?_⟩
    · simpa only [Finset.coe_insert, Finset.coe_erase] using hswap
    · intro y hy
      rcases Finset.mem_insert.mp hy with hyx | hy
      · subst y
        simpa [f'] using (show g ∈ W x from hxg)
      · have hyx : y ≠ x := fun h ↦ hxErase (h ▸ hy)
        obtain ⟨hye, hyB⟩ := Finset.mem_erase.mp hy
        simpa [f', hyx] using hother y hyB hye
    · rw [Finset.sum_insert hxErase, hrest, show f' x = g by simp [f'], ← hfg,
        Finset.add_sum_erase B f heB, hsum]
  · refine ⟨B, hB, f, ?_, hsum⟩
    intro y hy
    by_cases hye : y = e
    · subst y
      have hne : f e ≠ g := fun h ↦ hnew ⟨hy, h⟩
      simpa [V, hne] using hf e hy
    · exact hother y hy hye

/-- Insertion raises the rank exactly when the new ground element is outside the closure. -/
theorem rk_insert_step [Finite E] (M : Matroid E) (e : E) (he : e ∈ M.E) (X : Set E) :
    rk M (insert e X) = rk M X + (if e ∈ M.closure X then 0 else 1) := by
  by_cases h : e ∈ M.closure X
  · rw [ite_eq_left h, Nat.add_zero, rk, rk, ← M.eRk_closure_eq (insert e X),
      Matroid.closure_insert_eq_of_mem_closure h, M.eRk_closure_eq]
  · rw [ite_eq_right h, rk, rk, Matroid.eRk_insert_eq_add_one (M := M) ⟨he, h⟩,
      ENat.toNat_add (M.isRkFinite_set X).eRk_lt_top.ne (by simp), ENat.toNat_one]

/-- Rank is monotone for arbitrary subsets of the ambient finite type. -/
theorem rk_mono [Finite E] (M : Matroid E) {X Y : Set E} (h : X ⊆ Y) : rk M X ≤ rk M Y :=
  ENat.toNat_le_toNat (M.eRk_mono h) (M.isRkFinite_set Y).eRk_lt_top.ne

end SS3
