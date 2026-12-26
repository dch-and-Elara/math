import SS3.Defs

open Set Journal.Weights

namespace SS3

variable {E : Type*} [Finite E]

private theorem rado_rk_ne_top (M : Matroid E) (X : Set E) : M.eRk X ≠ ⊤ :=
  (M.isRkFinite_set X).eRk_lt_top.ne

private theorem rado_rk_mono {M : Matroid E} {X Y : Set E} (h : X ⊆ Y) :
    rk M X ≤ rk M Y :=
  ENat.toNat_le_toNat (M.eRk_mono h) (rado_rk_ne_top M Y)

private theorem rado_rk_union_le (M : Matroid E) (X Y : Set E) :
    rk M (X ∪ Y) ≤ rk M X + rk M Y := by
  have h := M.eRk_union_le_eRk_add_eRk X Y
  have hfinite : M.eRk X + M.eRk Y ≠ ⊤ := by
    simp
  simpa only [rk, ENat.toNat_add (rado_rk_ne_top M X) (rado_rk_ne_top M Y)] using
    ENat.toNat_le_toNat h hfinite

private theorem rado_exists_outside {M : Matroid E} {A X : Set E}
    (h : rk M X < rk M (A ∪ X)) : ∃ a ∈ A, a ∈ M.E \ M.closure X := by
  by_contra! hnone
  have hsub : (A ∪ X) ∩ M.E ⊆ M.closure X := by
    rintro a ⟨ha | ha, haE⟩
    · by_contra haX
      exact hnone a ha ⟨haE, haX⟩
    · exact M.inter_ground_subset_closure X ⟨ha, haE⟩
  have hle := M.eRk_mono hsub
  rw [M.eRk_inter_ground, M.eRk_closure_eq] at hle
  exact (not_lt_of_ge (ENat.toNat_le_toNat hle (rado_rk_ne_top M X))) h

private theorem rado_insert_ge {M : Matroid E} {X : Set E} {a : E} {k : ℕ}
    (ha : a ∈ M.E) (hk : k ≤ rk M X)
    (hout : rk M X = k → a ∉ M.closure X) : k + 1 ≤ rk M (insert a X) := by
  by_cases heq : rk M X = k
  · have h := M.eRk_insert_eq_add_one (e := a) (X := X) ⟨ha, hout heq⟩
    simpa only [rk, h, ENat.toNat_add (rado_rk_ne_top M X) (by simp : (1 : ℕ∞) ≠ ⊤),
      ENat.toNat_one] using Nat.add_le_add_right hk 1
  · have hmono := rado_rk_mono (M := M) (subset_insert a X)
    omega

-- Avoid the closure of the tight pair if there is one among B and C. When that
-- pair has rank at least three, at most one of its two sets can have rank one.
private theorem rado_pick_first {M : Matroid E} {A B C : Set E}
    (hA : 1 ≤ rk M A) (hB : 1 ≤ rk M B) (hC : 1 ≤ rk M C)
    (hAB : 2 ≤ rk M (A ∪ B)) (hAC : 2 ≤ rk M (A ∪ C))
    (hBC : 2 ≤ rk M (B ∪ C)) (hABC : 3 ≤ rk M ((A ∪ B) ∪ C)) :
    ∃ a ∈ A, M.Indep ({a} : Set E) ∧
      2 ≤ rk M (insert a B) ∧ 2 ≤ rk M (insert a C) ∧
      3 ≤ rk M (insert a (B ∪ C)) := by
  have hselect : ∃ a ∈ A, a ∈ M.E ∧ a ∉ M.closure ∅ ∧
      (rk M B = 1 → a ∉ M.closure B) ∧ (rk M C = 1 → a ∉ M.closure C) ∧
      (rk M (B ∪ C) = 2 → a ∉ M.closure (B ∪ C)) := by
    by_cases hpair : rk M (B ∪ C) = 2
    · have hlt : rk M (B ∪ C) < rk M (A ∪ (B ∪ C)) := by
        rw [← union_assoc]
        omega
      obtain ⟨a, ha, haE, hout⟩ := rado_exists_outside hlt
      exact ⟨a, ha, haE, fun h => hout (M.closure_mono (empty_subset _) h),
        fun _ h => hout (M.closure_mono subset_union_left h),
        fun _ h => hout (M.closure_mono subset_union_right h), fun _ => hout⟩
    · by_cases hB1 : rk M B = 1
      · have hC1 : rk M C ≠ 1 := by
          have hle := rado_rk_union_le M B C
          omega
        obtain ⟨a, ha, haE, hout⟩ :=
          rado_exists_outside (show rk M B < rk M (A ∪ B) by omega)
        exact ⟨a, ha, haE, fun h => hout (M.closure_mono (empty_subset _) h),
          fun _ => hout, fun h => (hC1 h).elim, fun h => (hpair h).elim⟩
      · by_cases hC1 : rk M C = 1
        · obtain ⟨a, ha, haE, hout⟩ :=
            rado_exists_outside (show rk M C < rk M (A ∪ C) by omega)
          exact ⟨a, ha, haE, fun h => hout (M.closure_mono (empty_subset _) h),
            fun h => (hB1 h).elim, fun _ => hout, fun h => (hpair h).elim⟩
        · obtain ⟨a, ha, haE, hout⟩ := rado_exists_outside
            (show rk M ∅ < rk M (A ∪ ∅) by
              rw [union_empty, show rk M ∅ = 0 by simp [rk]]
              omega)
          exact ⟨a, ha, haE, hout, fun h => (hB1 h).elim,
            fun h => (hC1 h).elim, fun h => (hpair h).elim⟩
  obtain ⟨a, ha, haE, ha0, haB, haC, haBC⟩ := hselect
  have haInd : M.Indep ({a} : Set E) := by
    simpa using ((M.empty_indep.notMem_closure_iff haE).mp ha0).1
  exact ⟨a, ha, haInd, rado_insert_ge haE hB haB,
    rado_insert_ge haE hC haC, rado_insert_ge haE hBC haBC⟩

private theorem rado_complete_pair {M : Matroid E} (hr : rank M = 3) {a b c : E}
    (hba : b ≠ a) (hpair : M.Indep ({b, a} : Set E))
    (hc : c ∈ M.E \ M.closure ({b, a} : Set E)) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ M.IsBase ({a, b, c} : Set E) := by
  obtain ⟨hi, hcne⟩ := (hpair.notMem_closure_iff hc.1).mp hc.2
  have hca : c ≠ a := fun h => hcne (by simp [h])
  have hcb : c ≠ b := fun h => hcne (by simp [h])
  have hRank : M.eRank = 3 := by
    have hfinite : M.eRank ≠ ⊤ := by
      rw [← M.eRk_ground]
      exact rado_rk_ne_top M M.E
    have h := ENat.natCast_toNat hfinite
    change (↑(rank M) : ℕ∞) = M.eRank at h
    simpa [hr] using h.symm
  have hbase : M.IsBase ({c, b, a} : Set E) := by
    refine hi.isBase_of_eRk_ge (Set.toFinite _) ?_
    rw [hRank, hi.eRk_eq_encard, encard_insert_of_notMem hcne, encard_pair hba]
    decide
  refine ⟨hba.symm, hca.symm, hcb.symm, ?_⟩
  convert hbase using 1
  ext e
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- The three-set Rado criterion for a rank-three matroid on a finite ambient type. -/
theorem rado_three {M : Matroid E} (hr : rank M = 3) {A B C : Set E}
    (hA : 1 ≤ rk M A) (hB : 1 ≤ rk M B) (hC : 1 ≤ rk M C)
    (hAB : 2 ≤ rk M (A ∪ B)) (hAC : 2 ≤ rk M (A ∪ C))
    (hBC : 2 ≤ rk M (B ∪ C)) (hABC : 3 ≤ rk M ((A ∪ B) ∪ C)) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      M.IsBase ({a, b, c} : Set E) := by
  obtain ⟨a, ha, haInd, haB, haC, haBC⟩ := rado_pick_first hA hB hC hAB hAC hBC hABC
  have extend (X : Set E) (hX : 2 ≤ rk M (insert a X)) :
      ∃ e ∈ X, e ∈ M.E \ M.closure ({a} : Set E) := by
    have haRank : rk M ({a} : Set E) = 1 := by simp [rk, haInd.eRk_eq_encard]
    apply rado_exists_outside
    rw [union_singleton, haRank]
    exact lt_of_lt_of_le (by decide : 1 < 2) hX
  obtain ⟨b, hb, hbOut⟩ := extend B haB
  obtain ⟨c, hc, hcOut⟩ := extend C haC
  obtain ⟨hab, hbne⟩ := (haInd.notMem_closure_iff hbOut.1).mp hbOut.2
  have hba : b ≠ a := by simpa using hbne
  by_cases hcab : c ∈ M.closure ({b, a} : Set E)
  · -- The two independent pairs through a span the same flat.
    obtain ⟨hac, hcne⟩ := (haInd.notMem_closure_iff hcOut.1).mp hcOut.2
    have hca : c ≠ a := by simpa using hcne
    have hclosures : M.closure ({c, a} : Set E) = M.closure ({b, a} : Set E) :=
      Matroid.closure_insert_congr ⟨hcab, hcOut.2⟩
    have habRank : rk M ({b, a} : Set E) = 2 := by
      simp [rk, hab.eRk_eq_encard, encard_pair hba]
    have hmono : rk M (insert a (B ∪ C)) ≤ rk M ((B ∪ C) ∪ {b, a}) := by
      apply rado_rk_mono
      rw [← union_singleton]
      exact union_subset_union Subset.rfl (singleton_subset_iff.mpr (by simp))
    obtain ⟨d, hd, hdOut⟩ := rado_exists_outside
      (show rk M ({b, a} : Set E) < rk M ((B ∪ C) ∪ {b, a}) by omega)
    rcases hd with hdB | hdC
    · have hdOut' : d ∈ M.E \ M.closure ({c, a} : Set E) := by
        rwa [hclosures]
      obtain ⟨hac', had, hcd, hbase⟩ := rado_complete_pair hr hca hac hdOut'
      refine ⟨a, ha, d, hdB, c, hc, had, hac', hcd.symm, ?_⟩
      convert hbase using 1
      ext e
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    · exact ⟨a, ha, b, hb, d, hdC, rado_complete_pair hr hba hab hdOut⟩
  · exact ⟨a, ha, b, hb, c, hc, rado_complete_pair hr hba hab ⟨hcOut.1, hcab⟩⟩

/-- The sum of three weights belongs to the basis sumset when their fibres
satisfy the three-set Rado criterion. The three weights may coincide. -/
theorem add_add_mem_sums_of_fibre_ranks {G : Type*} [AddCommGroup G] {M : Matroid E}
    (hr : rank M = 3) {W : E → Set G} {x y z : G}
    (hx : 1 ≤ rk M (fibre W x)) (hy : 1 ≤ rk M (fibre W y)) (hz : 1 ≤ rk M (fibre W z))
    (hxy : 2 ≤ rk M (fibre W x ∪ fibre W y))
    (hxz : 2 ≤ rk M (fibre W x ∪ fibre W z))
    (hyz : 2 ≤ rk M (fibre W y ∪ fibre W z))
    (hxyz : 3 ≤ rk M ((fibre W x ∪ fibre W y) ∪ fibre W z)) :
    x + y + z ∈ sums M W := by
  classical
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hbase⟩ :=
    rado_three hr hx hy hz hxy hxz hyz hxyz
  let f (e : E) : G := if e = a then x else if e = b then y else z
  have hfa : f a = x := by simp [f]
  have hfb : f b = y := by simp [f, hab.symm]
  have hfc : f c = z := by simp [f, hac.symm, hbc.symm]
  change ∃ B : Finset E, M.IsBase (B : Set E) ∧
    ∃ f : E → G, (∀ e ∈ B, f e ∈ W e) ∧ ∑ e ∈ B, f e = x + y + z
  refine ⟨{a, b, c}, by simpa using hbase, f, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hfa.symm ▸ ha
    · exact hfb.symm ▸ hb
    · exact hfc.symm ▸ hc
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, hfa, hfb, hfc, add_assoc]

end SS3
