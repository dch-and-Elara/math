import SS3.Defs
import Weights.Theorems

/-! Rational column representations of rank-two matroids. -/

noncomputable section

open Set Journal.Weights

namespace SS3

variable {E G : Type*} [Finite E] [AddCommGroup G]

private def singletonClosure (M : Matroid E) (e : E) : Set E :=
  M.closure {e}

private def rankTwoSlope (M : Matroid E) (e : E) : ℚ :=
  letI : Fintype (range (singletonClosure M)) := Fintype.ofFinite _
  ((Fintype.equivFin (range (singletonClosure M)) ⟨singletonClosure M e, mem_range_self e⟩).val : ℚ)

private theorem rankTwoSlope_eq_iff (M : Matroid E) (e f : E) :
    rankTwoSlope M e = rankTwoSlope M f ↔ M.closure {e} = M.closure {f} := by
  let : Fintype (range (singletonClosure M)) := Fintype.ofFinite _
  unfold rankTwoSlope
  constructor
  · intro h
    have hval := Nat.cast_injective (R := ℚ) h
    exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext hval))
  · intro h
    have hclass : (⟨singletonClosure M e, mem_range_self e⟩ : range (singletonClosure M)) =
        ⟨singletonClosure M f, mem_range_self f⟩ := Subtype.ext h
    rw [hclass]

/-- Assign each nonloop parallel class a distinct rational slope. Loops and elements
outside the ground set receive the zero column. -/
def rankTwoColumns (M : Matroid E) (e : E) : Fin 2 → ℚ := by
  classical
  exact if M.IsNonloop e then ![1, rankTwoSlope M e] else 0

private theorem rankTwoColumns_ne_zero (M : Matroid E) {e : E} (he : M.IsNonloop e) :
    rankTwoColumns M e ≠ 0 := by
  intro h
  have hfirst := congrFun h (0 : Fin 2)
  simp [rankTwoColumns, he] at hfirst

private theorem isColumnBasis_pair_iff (M : Matroid E) (e f : E) :
    IsColumnBasis (rankTwoColumns M) ![e, f] ↔ e ≠ f ∧ M.Indep {e, f} := by
  classical
  have he' : M.Indep {e, f} → M.IsNonloop e := fun h =>
    h.isNonloop_of_mem (mem_insert e _)
  have hf' : M.Indep {e, f} → M.IsNonloop f := fun h =>
    h.isNonloop_of_mem (mem_insert_of_mem _ (mem_singleton f))
  by_cases he : M.IsNonloop e
  · by_cases hf : M.IsNonloop f
    · simp [IsColumnBasis, basisMatrix, Matrix.det_fin_two, rankTwoColumns, he, hf,
        sub_ne_zero, Ne, eq_comm (a := rankTwoSlope M f), rankTwoSlope_eq_iff,
        he.closure_eq_closure_iff_eq_or_dep hf]
    · have hi : ¬ M.Indep {e, f} := fun h => hf (hf' h)
      simp [IsColumnBasis, basisMatrix, Matrix.det_fin_two, rankTwoColumns, he, hf, hi]
  · have hi : ¬ M.Indep {e, f} := fun h => he (he' h)
    simp [IsColumnBasis, basisMatrix, Matrix.det_fin_two, rankTwoColumns, he, hi]

omit [Finite E] in
private theorem eRank_eq_two {M : Matroid E} (hr : rank M = 2) : M.eRank = 2 :=
  (ENat.toNat_eq_iff (by decide : (2 : ℕ) ≠ 0)).mp hr

private theorem rankTwo_pair_isBase_iff (M : Matroid E) (hr : rank M = 2) (e f : E) :
    IsColumnBasis (rankTwoColumns M) ![e, f] ↔ M.IsBase {e, f} := by
  rw [isColumnBasis_pair_iff]
  constructor
  · rintro ⟨hne, hi⟩
    apply hi.isBase_of_eRk_ge (Set.toFinite _)
    rw [eRank_eq_two hr, hi.eRk_eq_encard, encard_pair hne]
  · intro hB
    refine ⟨?_, hB.indep⟩
    intro heq
    have hcard := hB.encard_eq_eRank
    simp [heq, eRank_eq_two hr] at hcard

omit [Finite E] in
private theorem twoTuple_eq (b : Fin 2 → E) : b = ![b 0, b 1] := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rfl

omit [Finite E] in
private theorem twoTuple_range (b : Fin 2 → E) : range b = {b 0, b 1} := by
  conv_lhs => rw [twoTuple_eq b, Matrix.range_cons_cons_empty]

/-- The ordered column bases are exactly the enumerations of matroid bases. -/
theorem isColumnBasis_rankTwoColumns_iff (M : Matroid E) (hr : rank M = 2) (b : Fin 2 → E) :
    IsColumnBasis (rankTwoColumns M) b ↔ M.IsBase (range b) := by
  conv_lhs => rw [twoTuple_eq b]
  rw [rankTwo_pair_isBase_iff M hr, twoTuple_range]

omit [Finite E] in
private theorem base_eq_pair (M : Matroid E) (hr : rank M = 2) {B : Set E} (hB : M.IsBase B) :
    ∃ e f, e ≠ f ∧ B = {e, f} :=
  encard_eq_two.mp (hB.encard_eq_eRank.trans (eRank_eq_two hr))

/-- The columns preserve the rank of every subset of the ambient type. -/
theorem finrank_span_rankTwoColumns (M : Matroid E) (hr : rank M = 2) (X : Set E) :
    Module.finrank ℚ (Submodule.span ℚ (rankTwoColumns M '' X)) = rk M X := by
  classical
  by_cases hpair : ∃ e ∈ X, ∃ f ∈ X, e ≠ f ∧ M.Indep {e, f}
  · obtain ⟨e, he, f, hf, hne, hi⟩ := hpair
    have hrk : M.eRk X = 2 := by
      refine ((M.eRk_le_eRank X).trans_eq (eRank_eq_two hr)).antisymm ?_
      exact Matroid.le_eRk_iff.mpr ⟨{e, f}, insert_subset he (singleton_subset_iff.mpr hf),
        hi, encard_pair hne⟩
    let b : Fin 2 → E := ![e, f]
    have hb : IsColumnBasis (rankTwoColumns M) b :=
      (isColumnBasis_pair_iff M e f).mpr ⟨hne, hi⟩
    have hsub : range (rankTwoColumns M ∘ b) ⊆ rankTwoColumns M '' X := by
      rintro _ ⟨i, rfl⟩
      refine ⟨b i, ?_, rfl⟩
      have h : b i ∈ range b := mem_range_self i
      rw [show range b = {e, f} from Matrix.range_cons_cons_empty _ _ _] at h
      exact (insert_subset he (singleton_subset_iff.mpr hf)) h
    have hlo := Submodule.finrank_mono (Submodule.span_mono (R := ℚ) hsub)
    rw [finrank_span_eq_card hb.linearIndependent, Fintype.card_fin] at hlo
    have hhi := Submodule.finrank_mono
      (le_top : Submodule.span ℚ (rankTwoColumns M '' X) ≤ ⊤)
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at hhi
    simpa [rk, hrk] using hhi.antisymm hlo
  · by_cases hnonloop : ∃ e ∈ X, M.IsNonloop e
    · obtain ⟨e, he, hne⟩ := hnonloop
      have hclass (f : E) (hf : f ∈ X) (hnf : M.IsNonloop f) :
          M.closure {e} = M.closure {f} := by
        apply (hne.closure_eq_closure_iff_eq_or_dep hnf).mpr
        by_cases hef : e = f
        · exact Or.inl hef
        · exact Or.inr fun hi => hpair ⟨e, he, f, hf, hef, hi⟩
      have hrk : M.eRk X = 1 := by
        have hsub : X ∩ M.E ⊆ M.closure {e} := by
          intro f hf
          by_cases hnf : M.IsNonloop f
          · rw [hclass f hf.1 hnf]
            exact M.mem_closure_self f hf.2
          · exact (M.isLoop_of_not_isNonloop hf.2 hnf).mem_closure _
        rw [← M.eRk_inter_ground X, ← Matroid.eRk_singleton_eq_one_iff.mpr hne]
        refine (le_trans (M.eRk_mono hsub) (M.eRk_closure_eq {e}).le).antisymm ?_
        exact M.eRk_mono (singleton_subset_iff.mpr ⟨he, hne.mem_ground⟩)
      have hspan : Submodule.span ℚ (rankTwoColumns M '' X) =
          Submodule.span ℚ {rankTwoColumns M e} := by
        apply le_antisymm
        · apply Submodule.span_le.mpr
          rintro _ ⟨f, hf, rfl⟩
          by_cases hnf : M.IsNonloop f
          · have hs := (rankTwoSlope_eq_iff M e f).mpr (hclass f hf hnf)
            have hc : rankTwoColumns M f = rankTwoColumns M e := by
              simp [rankTwoColumns, hne, hnf, hs]
            rw [hc]
            exact Submodule.subset_span (mem_singleton _)
          · simp [rankTwoColumns, hnf]
        · exact Submodule.span_mono (singleton_subset_iff.mpr ⟨e, he, rfl⟩)
      rw [hspan, finrank_span_singleton (rankTwoColumns_ne_zero M hne)]
      simp [rk, hrk]
    · have hrk : M.eRk X = 0 := Matroid.eRk_eq_zero_iff'.mpr fun f hf =>
        M.isLoop_of_not_isNonloop hf.2 (fun h => hnonloop ⟨f, hf.1, h⟩)
      have hspan : Submodule.span ℚ (rankTwoColumns M '' X) = ⊥ := by
        apply le_antisymm _ bot_le
        apply Submodule.span_le.mpr
        rintro _ ⟨f, hf, rfl⟩
        have hnf : ¬ M.IsNonloop f := fun h => hnonloop ⟨f, hf, h⟩
        simp [rankTwoColumns, hnf]
      simp [rk, hrk, hspan]

/-- The column and matroid basis sums agree for arbitrary weight lists. -/
theorem basisSums_rankTwoColumns (M : Matroid E) (hr : rank M = 2) (W : E → Set G) :
    basisSums (rankTwoColumns M) W = sums M W := by
  classical
  ext g
  constructor
  · rintro ⟨b, hb, u, hu, hg⟩
    have hne : b 0 ≠ b 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (hb.injective h)
    have hB : M.IsBase ({b 0, b 1} : Set E) := by
      rw [← twoTuple_range b]
      exact (isColumnBasis_rankTwoColumns_iff M hr b).mp hb
    let w (e : E) := if e = b 0 then u 0 else u 1
    refine ⟨{b 0, b 1}, by simpa using hB, w, ?_, ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simpa [w] using hu 0
      · simpa [w, hne.symm] using hu 1
    · simpa [w, Finset.sum_insert, hne, hne.symm, Fin.sum_univ_two] using hg
  · rintro ⟨B, hB, w, hw, hg⟩
    obtain ⟨e, f, hne, hset⟩ := base_eq_pair M hr hB
    have hfinset : B = {e, f} := Finset.coe_injective (by simpa using hset)
    subst B
    have hb : IsColumnBasis (rankTwoColumns M) ![e, f] :=
      (rankTwo_pair_isBase_iff M hr e f).mpr (by simpa using hB)
    refine ⟨![e, f], hb, w ∘ ![e, f], ?_, ?_⟩
    · intro i
      apply hw
      have h : ![e, f] i ∈ range ![e, f] := mem_range_self i
      apply Finset.mem_coe.mp
      simpa only [Finset.coe_insert, Finset.coe_singleton, Matrix.range_cons_cons_empty] using h
    · simpa [Fin.sum_univ_two, Finset.sum_insert, hne] using hg

/-- The aperiodic list-weight bound for every finite abstract rank-two matroid. -/
theorem fineBound_rank_two [Finite G] (M : Matroid E) (W : E → Set G)
    (hv : Valid W) (hr : rank M = 2) (ha : Aperiodic (sums M W)) : FineBound M W := by
  let v := rankTwoColumns M
  have hs := basisSums_rankTwoColumns M hr W
  have hb : ∃ b, IsColumnBasis v b := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    obtain ⟨e, f, _, rfl⟩ := base_eq_pair M hr hB
    exact ⟨![e, f], (rankTwo_pair_isBase_iff M hr e f).mpr hB⟩
  let (e : E) : Finite (W e) := inferInstance
  let : Finite (Copy W) := inferInstanceAs (Finite (Σ e, W e))
  let vCopy (c : Copy W) := v c.1
  let wCopy (c : Copy W) := c.2.val
  have hsCopy : basisSums v W = singleBasisSums vCopy wCopy :=
    basisSums_eq_singleBasisSums_copies v W
  have haCopy : Aperiodic (singleBasisSums vCopy wCopy) := by
    rw [← hsCopy, hs]
    exact ha
  have hbCopy : ∃ b, IsColumnBasis vCopy b := columnBasis_copies_exists hb hv
  have hc : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h := finite_single_aperiodic_bound (r := 1) vCopy wCopy hbCopy haCopy hc
  have hm : fibreRankSum v W = mass M W :=
    finsum_congr (fun g => finrank_span_rankTwoColumns M hr (fibre W g))
  rw [fibreRankSum_copies v W, hm, ← hsCopy, hs] at h
  change 1 + mass M W ≤ (sums M W).ncard + rank M
  rw [hr]
  exact h

end SS3

#print axioms SS3.fineBound_rank_two
