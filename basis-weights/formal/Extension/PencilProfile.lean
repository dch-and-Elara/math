import Extension.Pencil
import Extension.RankProfile

/-! The rank-profile bound for Gram-factor and positive semidefinite matrix pencils. -/

open Finset Matrix
open scoped Matrix ComplexOrder MatrixOrder Classical

namespace SS3

noncomputable section

variable {ι K G : Type*} [Fintype ι] [RCLike K] [AddCommGroup G] {d : ℕ}

/-- The profile rank of a quotient fibre is the rank of the sum on that fibre. -/
theorem pencilRankProfile_quotient_fibre (A : ι → Matrix (Fin d) (Fin d) K) (w : ι → G)
    (H : AddSubgroup G) (g : G ⧸ H) :
    pencilRankProfile A ((QuotientAddGroup.mk' H ∘ w) ⁻¹' ({g} : Set (G ⧸ H))) =
      (∑ i with QuotientAddGroup.mk' H (w i) = g, A i).rank := by
  simp only [pencilRankProfile, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]

section Factors

variable {J : ι → Type*} [∀ i, Fintype (J i)]

/-- Support of the pencil with explicit, possibly rectangular, Gram factors. -/
theorem pencil_support_eq_profileImage_of_factors
    (X : (i : ι) → Matrix (Fin d) (J i) K) (w : ι → G) (h : (∑ i, X i * (X i)ᴴ).PosDef) :
    ((pencilMatrix (fun i => X i * (X i)ᴴ) w).det.coeff.support : Set G) =
      profileImage (pencilRankProfile fun i => X i * (X i)ᴴ) w := by
  classical
  rw [pencilMatrix_eq_weightedGram X w,
    weightedGram_support_eq_basisSums_colMat _ _ (rank_pencilColumns_of_posDef X h),
    profileImage_eq (rank_pencilColumns X) (rk_pencilColumns_profile X) w]

/-- The profile lower bound for a positive-definite total of explicit Gram blocks. -/
theorem pencil_profileBound_of_factors
    (X : (i : ι) → Matrix (Fin d) (J i) K) (w : ι → G) (h : (∑ i, X i * (X i)ᴴ).PosDef) :
    profileBound (pencilRankProfile fun i => X i * (X i)ᴴ) w
      ((pencilMatrix (fun i => X i * (X i)ᴴ) w).det.coeff.support : Set G) := by
  rw [pencil_support_eq_profileImage_of_factors X w h]
  exact (colMat_linearModel (pencilColumns X).col).rankProfileBound
    (rank_pencilColumns X) (rk_pencilColumns_profile X) w

end Factors

omit [Fintype ι] in
private theorem pencil_sqrt_family (A : ι → Matrix (Fin d) (Fin d) K)
    (hA : ∀ i, (A i).PosSemidef) : (fun i => CFC.sqrt (A i) * (CFC.sqrt (A i))ᴴ) = A :=
  funext fun i => pencil_sqrt_mul_conjTranspose (hA i)

/-- Support of a positive semidefinite pencil with positive definite total. -/
theorem pencil_support_eq_profileImage (A : ι → Matrix (Fin d) (Fin d) K) (w : ι → G)
    (hA : ∀ i, (A i).PosSemidef) (h : (∑ i, A i).PosDef) :
    ((pencilMatrix A w).det.coeff.support : Set G) = profileImage (pencilRankProfile A) w := by
  let X (i : ι) := CFC.sqrt (A i)
  have hX : (fun i => X i * (X i)ᴴ) = A := pencil_sqrt_family A hA
  have hTotal : (∑ i, X i * (X i)ᴴ).PosDef := by
    change (∑ i, (fun j => X j * (X j)ᴴ) i).PosDef
    rw [hX]
    exact h
  simpa only [hX] using pencil_support_eq_profileImage_of_factors X w hTotal

/-- The two-sided support bound for a real or complex positive semidefinite matrix pencil. -/
theorem pencil_profileBound (A : ι → Matrix (Fin d) (Fin d) K) (w : ι → G)
    (hA : ∀ i, (A i).PosSemidef) (h : (∑ i, A i).PosDef) :
    profileBound (pencilRankProfile A) w ((pencilMatrix A w).det.coeff.support : Set G) := by
  let X (i : ι) := CFC.sqrt (A i)
  have hX : (fun i => X i * (X i)ᴴ) = A := pencil_sqrt_family A hA
  have hTotal : (∑ i, X i * (X i)ᴴ).PosDef := by
    change (∑ i, (fun j => X j * (X j)ᴴ) i).PosDef
    rw [hX]
    exact h
  simpa only [hX] using pencil_profileBound_of_factors X w hTotal

end

end SS3
