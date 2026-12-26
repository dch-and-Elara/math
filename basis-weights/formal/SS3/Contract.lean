import SS3.Defs

open Set Journal.Weights
open scoped Matroid Pointwise

namespace SS3

variable {E G : Type*} [AddCommGroup G]

/-- Inserting the contracted nonloop gives a base through that element. -/
theorem contract_isBase_iff (M : Matroid E) (e : E) (he : M.IsNonloop e) (B : Set E) :
    (M ／ ({e} : Set E)).IsBase B ↔ e ∉ B ∧ M.IsBase (insert e B) := by
  simp [he.indep.contract_isBase_iff, and_comm]

theorem rk_contract_add [Finite E] (M : Matroid E) (e : E) (he : M.IsNonloop e)
    (X : Set E) : rk (M ／ ({e} : Set E)) X + 1 = rk M (insert e X) := by
  obtain ⟨I, hI⟩ := (M ／ ({e} : Set E)).exists_isBasis' X
  have hground : (X ∩ (M ／ ({e} : Set E)).E) ∪ {e} = insert e X ∩ M.E := by
    ext x
    by_cases hxe : x = e
    · subst x
      simp [he.mem_ground]
    · simp [hxe]
  have hinsert : M.IsBasis' (insert e I) (insert e X) := by
    rw [Matroid.isBasis'_iff_isBasis_inter_ground, ← hground, ← Set.union_singleton]
    exact he.indep.union_isBasis_union_of_contract_isBasis hI.isBasis_inter_ground
  have heI : e ∉ I := fun h => (hI.indep.subset_ground h).2 (Set.mem_singleton e)
  rw [rk, rk, hI.eRk_eq_encard, hinsert.eRk_eq_encard, Set.encard_insert_of_notMem heI,
    ENat.toNat_add (Set.encard_ne_top_iff.2 (Set.toFinite I)) (by simp)]
  rfl

theorem rank_contract_add [Finite E] (M : Matroid E) (e : E) (he : M.IsNonloop e) :
    rank (M ／ ({e} : Set E)) + 1 = rank M := by
  have hground : (M ／ ({e} : Set E)).E ⊆ M.E := M.contract_ground_subset_ground _
  simpa only [rk, rank, Matroid.eRk_eq_eRank hground, Set.insert_eq_of_mem he.mem_ground,
    Matroid.eRk_ground] using rk_contract_add M e he M.E

private theorem erase_sum_mem_contract_sums [DecidableEq E] (M : Matroid E) (W : E → Set G)
    (e : E) (he : M.IsNonloop e) {B : Finset E} (hB : M.IsBase (B : Set E))
    (heB : e ∈ B) {f : E → G} (hf : ∀ x ∈ B, x ≠ e → f x ∈ W x) :
    (∑ x ∈ B.erase e, f x) ∈ sums (M ／ ({e} : Set E)) W := by
  refine ⟨B.erase e, (contract_isBase_iff M e he _).2 ⟨by simp, ?_⟩, f, ?_, rfl⟩
  · rw [← Finset.coe_insert, Finset.insert_erase heB]
    exact hB
  · intro x hx
    exact hf x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)

/-- The pointwise sum with the list at `e` consists of the sums from bases containing `e`. -/
theorem mem_through_sums_iff (M : Matroid E) (W : E → Set G) (e : E)
    (he : M.IsNonloop e) (s : G) :
    s ∈ W e + sums (M ／ ({e} : Set E)) W ↔
      ∃ B : Finset E, M.IsBase (B : Set E) ∧ e ∈ B ∧
        ∃ f : E → G, (∀ x ∈ B, f x ∈ W x) ∧ ∑ x ∈ B, f x = s := by
  classical
  constructor
  · intro hs
    obtain ⟨a, ha, c, ⟨B, hB, f, hf, hsum⟩, rfl⟩ := Set.mem_add.1 hs
    obtain ⟨heB, hbase⟩ := (contract_isBase_iff M e he (B : Set E)).1 hB
    have hupdate : ∀ x ∈ B, Function.update f e a x = f x := by
      intro x hx
      have hxe : x ≠ e := by
        intro h
        subst x
        exact heB hx
      exact Function.update_of_ne hxe a f
    refine ⟨insert e B, by simpa only [Finset.coe_insert] using hbase, by simp,
      Function.update f e a, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · simpa only [Function.update_self] using ha
      · rw [hupdate x hx]
        exact hf x hx
    · rw [Finset.sum_insert (show e ∉ B from heB), Function.update_self,
        Finset.sum_congr rfl hupdate, hsum]
  · rintro ⟨B, hB, heB, f, hf, hsum⟩
    refine Set.mem_add.2 ⟨f e, hf e heB, ∑ x ∈ B.erase e, f x,
      erase_sum_mem_contract_sums M W e he hB heB (fun x hx _ => hf x hx), ?_⟩
    rw [Finset.add_sum_erase B f heB, hsum]

theorem through_subset_sums (M : Matroid E) (W : E → Set G) (e : E) (he : M.IsNonloop e) :
    W e + sums (M ／ ({e} : Set E)) W ⊆ sums M W := by
  intro s hs
  obtain ⟨B, hB, _, f, hf, hsum⟩ := (mem_through_sums_iff M W e he s).1 hs
  exact ⟨B, hB, f, hf, hsum⟩

theorem saturated_mem_iff (M : Matroid E) (W : E → Set G) (hs : Saturated M W)
    (e : E) (he : M.IsNonloop e) (g : G) :
    g ∈ W e ↔ ∀ c ∈ sums (M ／ ({e} : Set E)) W, g + c ∈ sums M W := by
  classical
  constructor
  · intro hg c hc
    exact through_subset_sums M W e he (Set.add_mem_add hg hc)
  · intro hg
    let V : E → Set G := fun x => if x = e then insert g (W x) else W x
    have hWV : ∀ x, W x ⊆ V x := by
      intro x z hz
      by_cases hxe : x = e
      · subst x
        simpa only [V, ite_eq_left rfl] using Set.mem_insert_of_mem g hz
      · simpa only [V, ite_eq_right hxe] using hz
    have hVS : sums M V ⊆ sums M W := by
      rintro s ⟨B, hB, f, hf, hsum⟩
      have hrest : ∀ x ∈ B, x ≠ e → f x ∈ W x := by
        intro x hx hxe
        simpa [V, hxe] using hf x hx
      by_cases hnew : e ∈ B ∧ f e = g
      · obtain ⟨heB, hfe⟩ := hnew
        have hc := erase_sum_mem_contract_sums M W e he hB heB hrest
        have hsplit : g + (∑ x ∈ B.erase e, f x) = s := by
          rw [← hfe, Finset.add_sum_erase B f heB, hsum]
        exact hsplit ▸ hg _ hc
      · refine ⟨B, hB, f, ?_, hsum⟩
        intro x hx
        by_cases hxe : x = e
        · subst x
          have hmem : f e ∈ insert g (W e) := by simpa [V] using hf e hx
          exact (Set.mem_insert_iff.1 hmem).resolve_left (fun hfe => hnew ⟨hx, hfe⟩)
        · exact hrest x hx hxe
    exact hs V hWV hVS e (by simp [V])

end SS3
