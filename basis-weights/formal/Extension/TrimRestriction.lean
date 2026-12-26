import SS3.Theorem

open Set Matroid

namespace SS3

universe u

variable {E C : Type*}

/-- The part of the ground set with colour `i`. -/
def colourClass (M : Matroid E) (c : E → C) (i : C) : Set E :=
  {e ∈ M.E | c e = i}

private noncomputable def colourBasis (M : Matroid E) (c : E → C) (i : C) : Set E :=
  (M.exists_isBasis (colourClass M c i) (fun _ he => he.1)).choose

private theorem colourBasis_isBasis (M : Matroid E) (c : E → C) (i : C) :
    M.IsBasis (colourBasis M c i) (colourClass M c i) :=
  (M.exists_isBasis (colourClass M c i) (fun _ he => he.1)).choose_spec

private noncomputable def trimGround (M : Matroid E) (c : E → C) : Set E :=
  ⋃ i, colourBasis M c i

private theorem trimGround_subset (M : Matroid E) (c : E → C) :
    trimGround M c ⊆ M.E := by
  intro e he
  obtain ⟨i, hi⟩ := mem_iUnion.mp he
  exact (colourBasis_isBasis M c i).indep.subset_ground hi

/-- The restriction retaining one basis of each colour class. -/
noncomputable def colourTrim (M : Matroid E) (c : E → C) : Matroid E :=
  M ↾ trimGround M c

theorem colourTrim_eq_delete (M : Matroid E) (c : E → C) :
    colourTrim M c = M ＼ (M.E \ (colourTrim M c).E) := by
  exact (Matroid.delete_compl (trimGround_subset M c)).symm

theorem colourTrim_ground_subset (M : Matroid E) (c : E → C) :
    (colourTrim M c).E ⊆ M.E :=
  trimGround_subset M c

instance colourTrim_finite (M : Matroid E) (c : E → C) [M.Finite] :
    (colourTrim M c).Finite :=
  Matroid.restrict_finite (M.ground_finite.subset (trimGround_subset M c))

private theorem colourTrim_class_eq (M : Matroid E) (c : E → C) (i : C) :
    colourClass (colourTrim M c) c i = colourBasis M c i := by
  ext e
  constructor
  · rintro ⟨he, hei⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp he
    have hc := (colourBasis_isBasis M c j).subset hj
    rwa [hc.2.symm.trans hei] at hj
  · intro he
    exact ⟨mem_iUnion.mpr ⟨i, he⟩, ((colourBasis_isBasis M c i).subset he).2⟩

/-- Every colour class of the restriction is independent. -/
theorem colourTrim_indep (M : Matroid E) (c : E → C) (i : C) :
    (colourTrim M c).Indep {e ∈ (colourTrim M c).E | c e = i} := by
  change (colourTrim M c).Indep (colourClass (colourTrim M c) c i)
  rw [colourTrim_class_eq]
  exact (colourBasis_isBasis M c i).indep.indep_restrict_of_subset
    (fun _ he => mem_iUnion.mpr ⟨i, he⟩)

/-- The rank of any union of colour classes is preserved, including the
complement of any class. -/
theorem colourTrim_eRk_preimage (M : Matroid E) (c : E → C) (D : Set C) :
    (colourTrim M c).eRk (c ⁻¹' D) = M.eRk (c ⁻¹' D) := by
  change (M ↾ trimGround M c).eRk (c ⁻¹' D) = _
  rw [Matroid.restrict_eRk_eq']
  apply le_antisymm (M.eRk_mono inter_subset_left)
  calc
    M.eRk (c ⁻¹' D) = M.eRk ((c ⁻¹' D) ∩ M.E) := (M.eRk_inter_ground _).symm
    _ ≤ M.eRk (M.closure ((c ⁻¹' D) ∩ trimGround M c)) := by
      apply M.eRk_mono
      rintro e ⟨he, heM⟩
      have hecl := (colourBasis_isBasis M c (c e)).subset_closure ⟨heM, rfl⟩
      have hsub : colourBasis M c (c e) ⊆ (c ⁻¹' D) ∩ trimGround M c := by
        intro a ha
        have hca := ((colourBasis_isBasis M c (c e)).subset ha).2
        exact ⟨show c a ∈ D by rw [hca]; exact he, mem_iUnion.mpr ⟨c e, ha⟩⟩
      exact M.closure_subset_closure hsub hecl
    _ = M.eRk ((c ⁻¹' D) ∩ trimGround M c) := M.eRk_closure_eq _

theorem colourTrim_rank (M : Matroid E) (c : E → C) :
    rank (colourTrim M c) = rank M := by
  have hr := colourTrim_eRk_preimage M c univ
  simp only [preimage_univ, Matroid.eRk_univ_eq] at hr
  exact congrArg ENat.toNat hr

/-- Each basis can be moved into the restriction by same-colour exchanges.
The equality holds simultaneously for all additive relabelings of the colours. -/
theorem exists_isBase_colourTrim (M : Matroid E) (c : E → C) {B : Finset E}
    (hB : M.IsBase (B : Set E)) :
    ∃ B' : Finset E, (colourTrim M c).IsBase (B' : Set E) ∧
      ∀ {H : Type u} [AddCommMonoid H] (f : C → H),
        (∑ e ∈ B', f (c e)) = ∑ e ∈ B, f (c e) := by
  classical
  let bad (S : Finset E) := S.filter fun e => e ∉ trimGround M c
  suffices h : ∀ n (S : Finset E), (bad S).card = n → M.IsBase (S : Set E) →
      ∃ B' : Finset E, (colourTrim M c).IsBase (B' : Set E) ∧
        ∀ {H : Type u} [AddCommMonoid H] (f : C → H),
          (∑ e ∈ B', f (c e)) = ∑ e ∈ S, f (c e) by
    exact h _ B rfl hB
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hn hS
    by_cases hs : (S : Set E) ⊆ trimGround M c
    · exact ⟨S, (hS.isBasis_of_subset (hX := trimGround_subset M c) hs).isBase_restrict,
        fun _ => rfl⟩
    obtain ⟨e, heS, he⟩ := not_subset.mp hs
    have hcl := hS.indep.notMem_closure_sdiff_of_mem heS
    have hecl := (colourBasis_isBasis M c (c e)).subset_closure ⟨hS.subset_ground heS, rfl⟩
    obtain ⟨a, ha, hacl⟩ : ∃ a ∈ colourBasis M c (c e),
        a ∉ M.closure ((S : Set E) \ {e}) := by
      apply not_subset.mp
      intro hh
      exact hcl (M.closure_subset_closure_of_subset_closure hh hecl)
    have haG := (colourBasis_isBasis M c (c e)).subset ha
    have hat : a ∈ trimGround M c := mem_iUnion.mpr ⟨c e, ha⟩
    have haS : a ∉ S.erase e := by
      intro hm
      apply hacl
      rw [← Finset.coe_erase]
      exact M.subset_closure _ (fun _ hx => hS.subset_ground (Finset.mem_of_mem_erase hx)) hm
    have hnew : M.IsBase ((insert a (S.erase e) : Finset E) : Set E) := by
      simpa only [Finset.coe_insert, Finset.coe_erase] using
        hS.exchange_base_of_notMem_closure heS hacl haG.1
    have hlt : (bad (insert a (S.erase e))).card < n := by
      rw [← hn]
      change ((insert a (S.erase e)).filter (fun x => x ∉ trimGround M c)).card < _
      rw [Finset.filter_insert, ite_eq_right (not_not.mpr hat), Finset.filter_erase]
      exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨heS, he⟩)
    obtain ⟨B', hB', hf⟩ := ih _ hlt _ rfl hnew
    refine ⟨B', hB', ?_⟩
    intro H _ f
    rw [hf f, Finset.sum_insert haS, haG.2]
    exact Finset.add_sum_erase S (fun e => f (c e)) heS

variable {G : Type*} [AddCommGroup G]

/-- The full basis-sum set is preserved for every additive relabeling. -/
theorem basisSums_colourTrim_comp (M : Matroid E) (c : E → C) (f : C → G) :
    basisSums (colourTrim M c) (f ∘ c) = basisSums M (f ∘ c) := by
  ext s
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hsub := colourTrim_ground_subset M c
    have hI := (Matroid.isBase_restrict_iff hsub).mp hB
    have hsp : M.Spanning (trimGround M c) := by
      -- A colour basis spans its class, so their union spans the ground.
      apply (Matroid.spanning_iff_ground_subset_closure hsub).mpr
      intro e he
      exact M.closure_subset_closure (fun a ha => mem_iUnion.mpr ⟨c e, ha⟩)
        ((colourBasis_isBasis M c (c e)).subset_closure ⟨he, rfl⟩)
    exact ⟨B, hI.isBase_of_spanning hsp, rfl⟩
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨B', hB', hs⟩ := exists_isBase_colourTrim M c hB
    exact ⟨B', hB', hs f⟩

theorem basisSums_colourTrim (M : Matroid E) (w : E → G) :
    basisSums (colourTrim M w) w = basisSums M w :=
  basisSums_colourTrim_comp M w id

omit [AddCommGroup G] in
theorem colourTrim_mass (M : Matroid E) (w : E → G) :
    mass (colourTrim M w) (fun e => {w e}) = mass M (fun e => {w e}) := by
  apply finsum_congr
  intro g
  have hg : fibre (fun e => {w e}) g = w ⁻¹' {g} := by
    ext e
    simp [fibre, eq_comm]
  simpa only [rk, hg] using congrArg ENat.toNat (colourTrim_eRk_preimage M w {g})

end SS3
