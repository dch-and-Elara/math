import SS3.Defs

/-! Rado's rank criterion for independent representatives in finite matroids. -/

open Set
open scoped Matroid

namespace SS3

variable {E ι : Type*} {M : Matroid E}

private def indexUnion (A : ι → Set E) (S : Finset ι) : Set E := ⋃ i ∈ S, A i

private theorem rk_contract_add_ncard [M.Finite] {I : Set E} (hI : M.Indep I) (X : Set E) :
    rk (M ／ I) X + I.ncard = rk M (X ∪ I) := by
  obtain ⟨J, hJ, hIJ⟩ := hI.subset_isBasis'_of_subset (subset_union_right : I ⊆ X ∪ I)
  have hground : (X ∪ I) ∩ (M ／ I).E = X ∩ (M ／ I).E := by
    ext x
    simp only [mem_inter_iff, mem_union, Matroid.contract_ground, mem_sdiff]
    tauto
  have hJ' : (M ／ I).IsBasis' (J \ I) X := by
    rw [Matroid.isBasis'_iff_isBasis_inter_ground, ← hground,
      ← Matroid.isBasis'_iff_isBasis_inter_ground]
    exact hJ.contract_isBasis'_sdiff_of_subset hIJ
  simpa only [rk, hJ'.eRk_eq_encard, hJ.eRk_eq_encard, ← Set.ncard_def] using
    Set.ncard_sdiff_add_ncard_of_subset hIJ (M.ground_finite.subset hJ.indep.subset_ground)

private theorem representatives_ncard {T : Finset ι} {f : T → E} (hf : Function.Injective f) :
    (range f).ncard = T.card := by
  rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem combine_representatives {A : ι → Set E} {S T : Finset ι} [DecidableEq ι]
    {f : T → E} {g : (S \ T : Finset ι) → E}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hI : M.Indep (range f)) (hJ : (M ／ range f).Indep (range g))
    (hfA : ∀ i : T, f i ∈ A i) (hgA : ∀ i : (S \ T : Finset ι), g i ∈ A i) :
    ∃ e : S → E, Function.Injective e ∧ M.Indep (range e) ∧ ∀ i : S, e i ∈ A i := by
  obtain ⟨hdisj, hunion⟩ := hI.contract_indep_iff.mp hJ
  let rest (i : S) (hi : (i : ι) ∉ T) : (S \ T : Finset ι) :=
    ⟨i, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
  let e (i : S) : E := if hi : (i : ι) ∈ T then f ⟨i, hi⟩ else g (rest i hi)
  have left (i : S) (hi : (i : ι) ∈ T) : e i = f ⟨i, hi⟩ := dite_eq_left hi
  have right (i : S) (hi : (i : ι) ∉ T) : e i = g (rest i hi) := dite_eq_right hi
  refine ⟨e, ?_, hunion.subset ?_, ?_⟩
  · intro i j hij
    apply Subtype.ext
    by_cases hi : (i : ι) ∈ T <;> by_cases hj : (j : ι) ∈ T
    · rw [left i hi, left j hj] at hij
      exact congrArg (fun k : T => (k : ι)) (hf hij)
    · rw [left i hi, right j hj] at hij
      exact (Set.disjoint_left.mp hdisj ⟨rest j hj, rfl⟩ ⟨⟨i, hi⟩, hij⟩).elim
    · rw [right i hi, left j hj] at hij
      exact (Set.disjoint_left.mp hdisj ⟨rest i hi, rfl⟩ ⟨⟨j, hj⟩, hij.symm⟩).elim
    · rw [right i hi, right j hj] at hij
      exact congrArg (fun k : (S \ T : Finset ι) => (k : ι)) (hg hij)
  · rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ι) ∈ T
    · exact Or.inr ⟨⟨i, hi⟩, (left i hi).symm⟩
    · exact Or.inl ⟨rest i hi, (right i hi).symm⟩
  · intro i
    by_cases hi : (i : ι) ∈ T
    · rw [left i hi]
      exact hfA ⟨i, hi⟩
    · rw [right i hi]
      exact hgA (rest i hi)

private theorem rado_on_finset (A : ι → Set E) (S : Finset ι) (M : Matroid E) [M.Finite]
    (hall : ∀ T ⊆ S, T.card ≤ rk M (indexUnion A T)) :
    ∃ e : S → E, Function.Injective e ∧ M.Indep (range e) ∧ ∀ i : S, e i ∈ A i := by
  classical
  induction S using Finset.strongInduction generalizing M with
  | H S ih =>
    by_cases hS : S.Nonempty
    · -- Contract the representatives of a proper tight subfamily, or of one singleton.
      have step : ∃ T ⊆ S, T.Nonempty ∧ ∃ f : T → E,
          Function.Injective f ∧ M.Indep (range f) ∧ (∀ i : T, f i ∈ A i) ∧
          ∀ U ⊆ S \ T, U.card ≤ rk (M ／ range f) (indexUnion A U) := by
        by_cases htight : ∃ T ⊂ S, T.Nonempty ∧ rk M (indexUnion A T) = T.card
        · obtain ⟨T, hTS, hT, htight⟩ := htight
          obtain ⟨f, hf, hI, hA⟩ := ih T hTS M (fun U hU => hall U (hU.trans hTS.le))
          have hsize := representatives_ncard hf
          have hbasis : M.IsBasis' (range f) (indexUnion A T) := by
            refine hI.isBasis'_of_eRk_ge (Set.finite_range f) ?_ ?_
            · rintro _ ⟨i, rfl⟩
              exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨i.property, hA i⟩⟩
            · have hfin := (M.isRkFinite_set (indexUnion A T)).eRk_lt_top.ne
              rw [hI.eRk_eq_encard, ← (Set.finite_range f).cast_ncard_eq, hsize, ← htight, rk,
                ENat.natCast_toNat_eq_self.mpr hfin]
          refine ⟨T, hTS.le, hT, f, hf, hI, hA, ?_⟩
          intro U hU
          have hdisj : Disjoint U T := Finset.sdiff_disjoint.mono_left hU
          have h := hall (T ∪ U) (Finset.union_subset hTS.le (hU.trans Finset.sdiff_subset))
          rw [Finset.card_union_of_disjoint hdisj.symm] at h
          have hUnion : indexUnion A (T ∪ U) = indexUnion A U ∪ indexUnion A T := by
            simp only [indexUnion, ← Finset.mem_coe, Finset.coe_union, Set.biUnion_union, union_comm]
          rw [hUnion, union_comm, rk, ← hbasis.eRk_eq_eRk_union, ← rk, union_comm,
            ← rk_contract_add_ncard hI, hsize] at h
          omega
        · obtain ⟨i, hi⟩ := hS
          let T : Finset ι := {i}
          have hTS : T ⊆ S := Finset.singleton_subset_iff.mpr hi
          have hone : 1 ≤ rk M (A i) := by
            simpa [indexUnion, T, Finset.mem_singleton] using hall T hTS
          obtain ⟨J, hJ⟩ := M.exists_isBasis' (A i)
          have hJpos : 0 < J.ncard := by
            exact Nat.lt_of_succ_le (by simpa only [rk, hJ.eRk_eq_encard, ← Set.ncard_def] using hone)
          obtain ⟨a, ha⟩ := (Set.ncard_pos (M.ground_finite.subset hJ.indep.subset_ground)).mp hJpos
          let f : T → E := fun _ => a
          have hf : Function.Injective f := by
            intro j k _
            apply Subtype.ext
            have hj : (j : ι) = i := Finset.mem_singleton.mp j.property
            have hk : (k : ι) = i := Finset.mem_singleton.mp k.property
            exact hj.trans hk.symm
          have hI : M.Indep (range f) := hJ.indep.subset (by rintro _ ⟨_, rfl⟩; exact ha)
          have hA (j : T) : f j ∈ A j := by
            have hj : (j : ι) = i := Finset.mem_singleton.mp j.property
            exact hj.symm ▸ hJ.subset ha
          refine ⟨T, hTS, ⟨i, by simp [T]⟩, f, hf, hI, hA, ?_⟩
          intro U hU
          by_cases hUn : U.Nonempty
          · have hUS : U ⊂ S := by
              refine lt_of_le_of_ne (hU.trans Finset.sdiff_subset) ?_
              intro heq
              exact (Finset.mem_sdiff.mp (hU (heq.symm ▸ hi))).2 (by simp [T])
            have hlt : U.card < rk M (indexUnion A U) :=
              lt_of_le_of_ne (hall U hUS.le) (fun heq => htight ⟨U, hUS, hUn, heq.symm⟩)
            have hle : rk M (indexUnion A U) ≤ rk M (indexUnion A U ∪ range f) :=
              ENat.toNat_le_toNat (M.eRk_mono subset_union_left)
                (M.isRkFinite_set _).eRk_lt_top.ne
            rw [← rk_contract_add_ncard hI, representatives_ncard hf] at hle
            have hTcard : T.card = 1 := Finset.card_singleton i
            omega
          · simp [Finset.not_nonempty_iff_eq_empty.mp hUn]
      obtain ⟨T, hTS, hT, f, hf, hI, hA, hrest⟩ := step
      have hsmaller : S \ T ⊂ S := by
        refine lt_of_le_of_ne Finset.sdiff_subset ?_
        obtain ⟨i, hi⟩ := hT
        intro heq
        exact (Finset.mem_sdiff.mp (heq.symm ▸ hTS hi)).2 hi
      obtain ⟨g, hg, hJ, hgA⟩ := ih (S \ T) hsmaller (M ／ range f) hrest
      exact combine_representatives hf hg hI hJ hA hgA
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      let e (i : (∅ : Finset ι)) : E := (Finset.notMem_empty i.val i.property).elim
      have he : range e = ∅ := by
        rw [Set.range_eq_empty_iff]
        infer_instance
      exact ⟨e, fun {i} => (Finset.notMem_empty i.val i.property).elim,
        he.symm ▸ M.empty_indep, fun i => (Finset.notMem_empty i.val i.property).elim⟩

/-- Rado's theorem for a finite family of sets in a finite matroid. The sets
may overlap, repeat, and contain elements outside the ground set. -/
theorem exists_independent_representatives [Finite ι] (M : Matroid E) [M.Finite]
    (A : ι → Set E) (hall : ∀ S : Finset ι, S.card ≤ rk M (⋃ i ∈ S, A i)) :
    ∃ e : ι → E, Function.Injective e ∧ M.Indep (range e) ∧ ∀ i, e i ∈ A i := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨f, hf, hI, hA⟩ := rado_on_finset A Finset.univ M (fun S _ => hall S)
  let e (i : ι) : E := f ⟨i, Finset.mem_univ i⟩
  refine ⟨e, fun {_ _} h => congrArg Subtype.val (hf h), hI.subset ?_,
    fun i => hA ⟨i, Finset.mem_univ i⟩⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, Finset.mem_univ i⟩, rfl⟩

end SS3
