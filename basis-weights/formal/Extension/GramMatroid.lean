import Extension.Gram
import Extension.LinearMatroid
import SS3.Theorem

/-! Transfer from Gram determinant support to the abstract column matroid. -/

namespace SS3

variable {E K G : Type*} [Fintype E] [DecidableEq E] [RCLike K] [AddCommGroup G] {n : ℕ}

/-- In the full-row-rank case, the Gram support is the column matroid's basis-sum set. -/
theorem weightedGram_support_eq_basisSums_colMat (A : Matrix (Fin n) E K) (w : E → G)
    (hRank : rank (colMat A.col) = n) :
    ((weightedGram A w).det.coeff.support : Set G) = basisSums (colMat A.col) w := by
  have hRank' : (colMat A.col).eRank = (n : ℕ∞) := calc
    _ = (rank (colMat A.col) : ℕ∞) :=
      (ENat.natCast_toNat ((Matroid.eRank_ne_top_iff _).2 inferInstance)).symm
    _ = (n : ℕ∞) := by rw [hRank]
  rw [weightedGram_support_eq_columnSums]
  ext g
  constructor
  · rintro ⟨s, hi, hsum⟩
    have hIndep : (colMat A.col).Indep (s.val : Set E) := (colMat_indep_iff _ _).2 hi
    refine ⟨s.val, hIndep.isBase_of_eRk_ge (Finset.finite_toSet _) ?_, hsum⟩
    rw [hRank', hIndep.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, s.property, Fintype.card_fin]
  · rintro ⟨B, hB, hsum⟩
    have hcard := hB.encard_eq_eRank
    rw [Set.encard_coe_eq_coe_finsetCard, hRank', ENat.natCast_inj, ← Fintype.card_fin n] at hcard
    exact ⟨⟨B, hcard⟩, (colMat_indep_iff _ _).1 hB.indep, hsum⟩

end SS3
