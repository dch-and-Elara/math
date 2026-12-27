import Affine.FiniteObservation
import Affine.Noise
import Affine.SpectralMoment
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval

open scoped BigOperators
open Finset Matrix

namespace Affine.FiniteAlphabet

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Fintype R] [CommRing R]

noncomputable def energy (S : Finset ι) (f : (ι → R) → ℝ) : ℝ :=
  revealEval S f (fun t => t ^ 2)

/-- Subset-sum Möbius inversion. -/
noncomputable def subsetDifference (E : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ T ∈ Iic S, IncidenceAlgebra.mu ℝ T S * E T

theorem sum_subsetDifference (S : Finset ι) (E : Finset ι → ℝ) :
    ∑ T ∈ Iic S, subsetDifference E T = E S := by
  classical
  unfold subsetDifference
  have interchange : (∑ T ∈ Iic S, ∑ U ∈ Iic T,
      IncidenceAlgebra.mu ℝ U T * E U) =
      ∑ U ∈ Iic S, ∑ T ∈ Icc U S, IncidenceAlgebra.mu ℝ U T * E U := by
    rw [sum_sigma' (Iic S) (fun T => Iic T), sum_sigma' (Iic S) (fun U => Icc U S)]
    apply sum_nbij' (fun ⟨a,b⟩ => ⟨b,a⟩) (fun ⟨a,b⟩ => ⟨b,a⟩)
    · intro i hi
      simp only [mem_sigma, mem_Iic, mem_Icc] at *
      exact ⟨hi.2.trans hi.1, hi.2, hi.1⟩
    · intro i hi
      simp only [mem_sigma, mem_Iic, mem_Icc] at *
      exact ⟨hi.2.2, hi.2.1⟩
    · intros; rfl
    · intros; rfl
    · intros; rfl
  rw [interchange]
  have h (U : Finset ι) :
      ∑ T ∈ Icc U S, IncidenceAlgebra.mu ℝ U T = if U = S then 1 else 0 := by
    have h' := congrArg (fun a : IncidenceAlgebra ℝ (Finset ι) => a U S)
      (IncidenceAlgebra.mu_mul_zeta (α := Finset ι) ℝ)
    rw [IncidenceAlgebra.one_apply, IncidenceAlgebra.mul_apply] at h'
    refine Eq.trans ?_ h'
    apply sum_congr rfl
    intro T hT
    rw [IncidenceAlgebra.zeta_apply, ite_eq_left (mem_Icc.mp hT).2, mul_one]
  simp_rw [← sum_mul, h, ite_mul, zero_mul, one_mul]
  simp [eq_comm]

theorem unique_subsetDifference (E w : Finset ι → ℝ)
    (h : ∀ J, E J = ∑ S ∈ Iic J, w S) : w = subsetDifference E := by
  funext S
  exact IncidenceAlgebra.moebius_inversion_bot w E h S

/-- Support masses, recovered uniquely from the squared posterior means. -/
noncomputable def supportMass (f : (ι → R) → ℝ) (S : Finset ι) : ℝ :=
  subsetDifference (fun T => energy T f) S

omit [CommRing R] in
theorem sum_supportMass (S : Finset ι) (f : (ι → R) → ℝ) :
    ∑ T ∈ Iic S, supportMass f T = energy S f :=
  sum_subsetDifference S _

theorem unique_supportMass (f : (ι → R) → ℝ) (w : Finset ι → ℝ)
    (h : ∀ J, energy J f = ∑ S ∈ Iic J, w S) :
    w = supportMass f :=
  unique_subsetDifference _ _ h


noncomputable def resamplingNoise (ρ : ℝ) (f : (ι → R) → ℝ) : ℝ :=
  ∑ J, maskProb ρ J * energy J f

noncomputable def degreeMoment (α : ℝ) (f : (ι → R) → ℝ) : ℝ :=
  Spectral.moment (fun S : Finset ι => S.card) α (supportMass f)

theorem resamplingNoise_spectrum (ρ : ℝ) (f : (ι → R) → ℝ) :
    resamplingNoise ρ f = Spectral.noise (fun S : Finset ι => S.card) ρ (supportMass f) := by
  unfold resamplingNoise Spectral.noise
  simp_rw [← sum_supportMass]
  -- Rewrite the inner interval as a subset filter before exchanging the sums.
  have h (J : Finset ι) :
      ∑ S ∈ Iic J, supportMass f S = ∑ S, if S ⊆ J then supportMass f S else 0 := by
    rw [← sum_filter]
    congr 1
    ext S
    simp only [mem_Iic, mem_filter, mem_univ, true_and]
  simp_rw [h, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  have he (J : Finset ι) :
      maskProb ρ J * (if S ⊆ J then supportMass f S else 0) =
        (if S ⊆ J then maskProb ρ J else 0) * supportMass f S := by
    split_ifs <;> simp
  simp_rw [he, ← sum_mul, maskProb_superset]

theorem energy_univ (f : (ι → R) → ℝ) : energy univ f = 𝔼 x, f x ^ 2 := by
  have hp (x : ι → R) : posterior univ f x = f x := by
    unfold posterior
    have he (w : Rest R (univ : Finset ι)) :
        (nativeSplit univ).symm ((nativeSplit univ x).1, w) = x := by
      funext i
      simp [nativeSplit, Equiv.piEquivPiSubtypeProd]
    simp [he]
  unfold energy revealEval
  simp_rw [hp]

theorem supportMass_total (f : (ι → R) → ℝ) :
    ∑ S, supportMass f S = 𝔼 x, f x ^ 2 := by
  rw [← energy_univ, ← sum_supportMass]
  congr 1
  ext S
  simp

noncomputable def localAllMatch [IsLocalRing R] (A : Matrix ι ι R) (hA : IsUnit A.det) :
    Equiv.Perm (Finset ι) := by
  classical
  letI : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  exact Set.powersetCard.prodEquiv.symm.trans
    ((Equiv.sigmaCongrRight (fun k => Classical.choose (local_reveal_matching A hA k))).trans
      Set.powersetCard.prodEquiv)

theorem localAllMatch_card [IsLocalRing R] (A : Matrix ι ι R) (hA : IsUnit A.det)
    (S : Finset ι) : (localAllMatch A hA S).card = S.card := by
  classical
  letI : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  exact (Classical.choose (local_reveal_matching A hA S.card) ⟨S, rfl⟩).prop

theorem localAllMatch_comparison [IsLocalRing R] (A : Matrix ι ι R) (b : ι → R)
    (hA : IsUnit A.det) (ord : ι → LinearOrder R) (g : (ι → R) → ℝ)
    (hf : OrderedCoordinates ord (g ∘ affineMap A b)) (S : Finset ι) :
    energy S g ≤ energy (localAllMatch A hA S) (g ∘ affineMap A b) := by
  classical
  letI : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let T : Reveal ι S.card := ⟨S, rfl⟩
  let e := Classical.choose (local_reveal_matching A hA S.card)
  exact reveal_comparison A b hA T (e T) (Classical.choose_spec (local_reveal_matching A hA S.card) T)
    ord g hf _ square_convex

theorem local_resampling_noise_observed [IsLocalRing R] (A : Matrix ι ι R) (b : ι → R)
    (hA : IsUnit A.det) (ord : ι → LinearOrder R) (g : (ι → R) → ℝ)
    (hf : OrderedCoordinates ord (g ∘ affineMap A b)) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    resamplingNoise ρ g ≤ resamplingNoise ρ (g ∘ affineMap A b) := by
  unfold resamplingNoise
  rw [← Equiv.sum_comp (localAllMatch A hA) (fun S => maskProb ρ S * energy S (g ∘ affineMap A b))]
  apply sum_le_sum
  intro S _
  have h : maskProb ρ (localAllMatch A hA S) = maskProb ρ S := by
    simp [maskProb, card_compl, localAllMatch_card]
  rw [h]
  exact mul_le_mul_of_nonneg_left (localAllMatch_comparison A b hA ord g hf S)
    (mul_nonneg (pow_nonneg hρ _) (pow_nonneg (sub_nonneg.mpr hρ') _))

theorem invertible_inverse_unit (A : Matrix ι ι R) (hA : IsUnit A.det) :
    IsUnit A⁻¹.det := by
  exact ⟨⟨_, _, det_nonsing_inv_mul_det A hA, mul_comm A.det A⁻¹.det ▸ det_nonsing_inv_mul_det A hA⟩, rfl⟩

theorem affineMap_cancel (A : Matrix ι ι R) (b : ι → R) (hA : IsUnit A.det) (x : ι → R) :
    affineMap A b (affineMap A⁻¹ (-(A⁻¹ *ᵥ b)) x) = x := by
  simp [affineMap, mulVec_add, mulVec_neg, matrix_inverse_cancel A hA]

theorem local_resampling_noise [IsLocalRing R] (L : Matrix ι ι R) (b : ι → R)
    (hL : IsUnit L.det) (ord : ι → LinearOrder R) (f : (ι → R) → ℝ)
    (hf : OrderedCoordinates ord f) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    resamplingNoise ρ (f ∘ affineMap L b) ≤ resamplingNoise ρ f := by
  have he : (f ∘ affineMap L b) ∘ affineMap L⁻¹ (-(L⁻¹ *ᵥ b)) = f := by
    funext x
    simp [affineMap_cancel L b hL]
  have h := local_resampling_noise_observed L⁻¹ (-(L⁻¹ *ᵥ b)) (invertible_inverse_unit L hL)
    ord (f ∘ affineMap L b) (by rwa [he]) ρ hρ hρ'
  rwa [he] at h

theorem local_degree_moment [IsLocalRing R] (L : Matrix ι ι R) (b : ι → R)
    (hL : IsUnit L.det) (ord : ι → LinearOrder R) (f : (ι → R) → ℝ)
    (hf : OrderedCoordinates ord f) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    degreeMoment p f ≤ degreeMoment p (f ∘ affineMap L b) := by
  apply Spectral.moments_of_noise (fun S : Finset ι => S.card) _ _ hp hp'
  · simp only [supportMass_total]
    exact (Fintype.expect_equiv (affineBijection L b hL) _ _ (fun _ => rfl)).symm
  · intro ρ hρ hρ'
    simp only [← resamplingNoise_spectrum]
    exact local_resampling_noise L b hL ord f hf ρ hρ hρ'

#print axioms sum_supportMass
#print axioms local_resampling_noise
#print axioms local_degree_moment

end Affine.FiniteAlphabet



