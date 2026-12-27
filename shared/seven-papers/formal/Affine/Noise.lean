import Affine.Walsh
import Affine.Rigidity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open scoped BigOperators
open Finset Matrix

namespace Affine

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def maskProb (ρ : ℝ) (J : Finset ι) : ℝ :=
  ρ ^ J.card * (1 - ρ) ^ Jᶜ.card

noncomputable def noise (ρ : ℝ) (f : Cube ι → ℝ) : ℝ :=
  ∑ S, ρ ^ S.card * walshCoeff f S ^ 2

noncomputable def moment (α : ℝ) (f : Cube ι → ℝ) : ℝ :=
  ∑ S, (S.card : ℝ) ^ α * walshCoeff f S ^ 2

theorem maskProb_superset (ρ : ℝ) (S : Finset ι) :
    (∑ J, if S ⊆ J then maskProb ρ J else 0) = ρ ^ S.card := by
  classical
  let on (i : ι) : ℝ := if i ∈ S then 0 else 1 - ρ
  have hf (J : Finset ι) :
      (∏ _i ∈ J, ρ) * (∏ i ∈ Jᶜ, on i) = if S ⊆ J then maskProb ρ J else 0 := by
    by_cases h : S ⊆ J
    · have he : (∏ i ∈ Jᶜ, on i) = ∏ _i ∈ Jᶜ, (1 - ρ) := by
        apply prod_congr rfl
        intro i hi
        have hn : i ∉ S := fun e => (mem_compl.mp hi) (h e)
        simp [on, hn]
      simp [h, he, maskProb]
    · obtain ⟨i, hi, hj⟩ := not_subset.mp h
      have hz : (∏ i ∈ Jᶜ, on i) = 0 := prod_eq_zero (mem_compl.mpr hj) (by simp [on, hi])
      simp [h, hz]
  simp_rw [← hf]
  rw [← Fintype.prod_add]
  have he (i : ι) : ρ + on i = if i ∈ S then ρ else 1 := by
    by_cases hi : i ∈ S <;> simp [on, hi]
  simp_rw [he]
  rw [Finset.prod_ite_mem]
  simp

theorem noise_reveal (ρ : ℝ) (f : Cube ι → ℝ) :
    noise ρ f = ∑ J, maskProb ρ J * revealEval J f (fun t => t ^ 2) := by
  unfold noise
  simp_rw [reveal_parseval, mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro S _
  have he (J : Finset ι) :
      maskProb ρ J * (if S ⊆ J then walshCoeff f S ^ 2 else 0) =
      (if S ⊆ J then maskProb ρ J else 0) * walshCoeff f S ^ 2 := by
    split_ifs <;> simp
  simp_rw [he, ← sum_mul, maskProb_superset]

noncomputable def allMatch (A : Matrix ι ι Bit) (hA : A.det ≠ 0) : Equiv.Perm (Finset ι) := by
  classical
  letI : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  exact Set.powersetCard.prodEquiv.symm.trans
    ((Equiv.sigmaCongrRight (fun k => Classical.choose (reveal_matching A hA k))).trans
      Set.powersetCard.prodEquiv)

theorem allMatch_card (A : Matrix ι ι Bit) (hA : A.det ≠ 0) (S : Finset ι) :
    (allMatch A hA S).card = S.card := by
  classical
  letI : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  unfold allMatch
  exact (Classical.choose (reveal_matching A hA S.card) ⟨S, rfl⟩).prop

theorem allMatch_comparison (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    (g : Cube ι → ℝ) (hf : IsIncreasing (g ∘ affine A b))
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) (S : Finset ι) :
    revealEval S g φ ≤ revealEval (allMatch A hA S) (g ∘ affine A b) φ := by
  classical
  letI : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let R : Reveal ι S.card := ⟨S, rfl⟩
  let e := Classical.choose (reveal_matching A hA S.card)
  have he := Classical.choose_spec (reveal_matching A hA S.card)
  exact reveal_comparison A b hA R (e R) (he R) g hf φ hφ

theorem square_convex : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y)),
    congrArg (fun t => t * (a*x^2 + b*y^2)) hab]

theorem maskProb_match (A : Matrix ι ι Bit) (hA : A.det ≠ 0) (ρ : ℝ) (S : Finset ι) :
    maskProb ρ (allMatch A hA S) = maskProb ρ S := by
  simp [maskProb, Finset.card_compl, allMatch_card]

theorem noise_comparison_observed (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    (g : Cube ι → ℝ) (hf : IsIncreasing (g ∘ affine A b)) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    noise ρ g ≤ noise ρ (g ∘ affine A b) := by
  rw [noise_reveal, noise_reveal]
  rw [← Equiv.sum_comp (allMatch A hA)
    (fun S => maskProb ρ S * revealEval S (g ∘ affine A b) (fun t => t ^ 2))]
  apply sum_le_sum
  intro S _
  rw [maskProb_match]
  exact mul_le_mul_of_nonneg_left (allMatch_comparison A b hA g hf _ square_convex S)
    (mul_nonneg (pow_nonneg hρ _) (pow_nonneg (sub_nonneg.mpr hρ') _))

/-- Manuscript 2246, Theorem 1(i), including both endpoints. -/
theorem noise_comparison (L : Matrix ι ι Bit) (b : Cube ι) (hL : L.det ≠ 0)
    (f : Cube ι → ℝ) (hf : IsIncreasing f) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    noise ρ (f ∘ affine L b) ≤ noise ρ f := by
  have he : (f ∘ affine L b) ∘ affine L⁻¹ (inverseOffset L b) = f := by
    funext x
    simp [affine_cancel L b hL]
  have hn := noise_comparison_observed L⁻¹ (inverseOffset L b) (affine_inverse_det L hL)
    (f ∘ affine L b) (by rw [he]; exact hf) ρ hρ hρ'
  rwa [he] at hn

theorem matched_reveals_eq_of_noise_eq (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    (g : Cube ι → ℝ) (hf : IsIncreasing (g ∘ affine A b)) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (he : noise ρ g = noise ρ (g ∘ affine A b)) (S : Finset ι) :
    revealEval S g (fun t => t ^ 2) =
      revealEval (allMatch A hA S) (g ∘ affine A b) (fun t => t ^ 2) := by
  let D (S : Finset ι) := revealEval (allMatch A hA S) (g ∘ affine A b) (fun t => t ^ 2) -
    revealEval S g (fun t => t ^ 2)
  have hm (S : Finset ι) : 0 < maskProb ρ S :=
    mul_pos (pow_pos hρ _) (pow_pos (sub_pos.mpr hρ') _)
  have hD (S : Finset ι) : 0 ≤ D S :=
    sub_nonneg.mpr (allMatch_comparison A b hA g hf _ square_convex S)
  have hz : ∑ S, maskProb ρ S * D S = 0 := by
    simp only [D, mul_sub, sum_sub_distrib]
    have hn := congrArg id he
    rw [id_eq, noise_reveal, noise_reveal] at hn
    rw [← Equiv.sum_comp (allMatch A hA)
      (fun S => maskProb ρ S * revealEval S (g ∘ affine A b) (fun t => t ^ 2))] at hn
    simpa [maskProb_match] using sub_eq_zero.mpr hn.symm
  have hS := (sum_eq_zero_iff_of_nonneg
    (fun J (_ : J ∈ univ) => mul_nonneg (hm J).le (hD J))).mp hz S (mem_univ S)
  have hzero := (mul_eq_zero.mp hS).resolve_left (hm S).ne'
  exact (sub_eq_zero.mp hzero).symm

#print axioms noise_comparison
#print axioms matched_reveals_eq_of_noise_eq

end Affine

