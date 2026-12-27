import Affine.FirstLevel

open scoped BigOperators
open Finset

namespace Affine.FiniteAlphabet

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype S]
variable [Nonempty R] [Nonempty S]
set_option linter.unusedSectionVars false

theorem posterior_singleton_update (i : ι) (f : (ι → R) → ℝ) (x : ι → R) :
    posterior {i} f x = 𝔼 y, f (Function.update y i (x i)) := by
  rw [posterior_splice]
  apply expect_congr rfl
  intro y _
  congr 1
  funext j
  by_cases h : j = i <;> simp [splice, h]

theorem posterior_alphabet_equiv (e : R ≃ S) (J : Finset ι) (f : (ι → S) → ℝ)
    (x : ι → R) :
    posterior J (fun y => f (e ∘ y)) x = posterior J f (e ∘ x) := by
  simp only [posterior_splice]
  apply Fintype.expect_equiv (Equiv.piCongrRight (fun _ : ι => e))
  intro y
  congr 1
  funext i
  by_cases h : i ∈ J <;> simp [splice, h]

theorem energy_alphabet_equiv (e : R ≃ S) (J : Finset ι) (f : (ι → S) → ℝ) :
    energy J (fun y => f (e ∘ y)) = energy J f := by
  unfold energy revealEval
  simp only [posterior_alphabet_equiv]
  exact Fintype.expect_equiv (Equiv.piCongrRight (fun _ : ι => e)) _ _ (fun _ => rfl)

theorem supportMass_alphabet_equiv (e : R ≃ S) (f : (ι → S) → ℝ) (J : Finset ι) :
    supportMass (fun y => f (e ∘ y)) J = supportMass f J := by
  simp [supportMass, subsetDifference, energy_alphabet_equiv]

theorem degreeMoment_alphabet_equiv (e : R ≃ S) (α : ℝ) (f : (ι → S) → ℝ) :
    degreeMoment α (fun y => f (e ∘ y)) = degreeMoment α f := by
  simp [degreeMoment, Spectral.moment, supportMass_alphabet_equiv]

theorem resamplingNoise_alphabet_equiv (e : R ≃ S) (ρ : ℝ) (f : (ι → S) → ℝ) :
    resamplingNoise ρ (fun y => f (e ∘ y)) = resamplingNoise ρ f := by
  simp [resamplingNoise, energy_alphabet_equiv]

/-- The first degree moment is the sum of conditional variance contributions. -/
theorem degreeMoment_one_complements [CommRing R] (f : (ι → R) → ℝ) :
    degreeMoment 1 f =
      ∑ i : ι, (energy univ f - energy (univ.erase i) f) := by
  classical
  have he (i : ι) : energy univ f - energy (univ.erase i) f =
      ∑ J : Finset ι, if i ∈ J then supportMass f J else 0 := by
    rw [← sum_supportMass (univ : Finset ι) f, ← sum_supportMass (univ.erase i) f]
    rw [show Iic (univ : Finset ι) = univ by ext; simp only [mem_Iic, mem_univ, subset_univ],
      ← sum_filter]
    have hfilter : univ.filter (fun J : Finset ι => i ∉ J) = Iic (univ.erase i) := by
      ext J
      simp only [mem_filter, mem_univ, true_and, mem_Iic]
      exact ⟨fun h j hj => mem_erase.mpr ⟨fun hij => h (hij ▸ hj), mem_univ _⟩,
        fun h hj => (mem_erase.mp (h hj)).1 rfl⟩
    rw [← hfilter]
    have hh := sum_filter_add_sum_filter_not (s := (univ : Finset (Finset ι)))
      (p := fun J => i ∈ J) (f := fun J => supportMass f J)
    linarith only [hh]
  simp_rw [he]
  rw [sum_comm]
  unfold degreeMoment Spectral.moment
  apply sum_congr rfl
  intro J _
  rw [← sum_filter]
  simp [Real.rpow_one, nsmul_eq_mul]

/-- The variance contribution equals a half mean-square difference of two fiber values. -/
theorem complement_energy_difference (f : (ι → R) → ℝ) (i : ι) :
    energy univ f - energy (univ.erase i) f =
    (𝔼 x, 𝔼 u : R, (f x - f (Function.update x i u)) ^ 2) / 2 := by
  have hp (x : ι → R) :
      posterior (univ.erase i) f x = 𝔼 u : R, f (Function.update x i u) := by
    rw [posterior_splice]
    have h (y : ι → R) : splice (univ.erase i) x y = Function.update x i (y i) := by
      funext j
      by_cases hj : j = i <;> simp [splice, hj]
    simp_rw [h]
    let e := nativeSplit (R := R) ({i} : Finset ι)
    have hE : (𝔼 y : ι → R, f (Function.update x i (y i))) =
        𝔼 z : ({i} : Finset ι) → R, f (Function.update x i (z ⟨i,mem_singleton_self i⟩)) := by
      rw [show (𝔼 y : ι → R, f (Function.update x i (y i))) =
          (𝔼 z : (({i} : Finset ι) → R) × Rest R {i},
            f (Function.update x i (z.1 ⟨i,mem_singleton_self i⟩))) from
        Fintype.expect_equiv e _ _ (fun _ => rfl), mean_prod]
      simp
    rw [hE]
    let e' : (({i} : Finset ι) → R) ≃ R := Equiv.ofBijective
      (fun z => z ⟨i,mem_singleton_self i⟩)
      ⟨fun _ _ h => funext fun j => (Subsingleton.elim j ⟨i,mem_singleton_self i⟩) ▸ h,
        fun a => ⟨fun _ => a,rfl⟩⟩
    exact Fintype.expect_equiv e' _ _ (fun _ => rfl)
  have hswap : (𝔼 x : ι → R, 𝔼 u : R, f (Function.update x i u) ^ 2) = 𝔼 x, f x ^ 2 := by
    let e : ((ι → R) × R) ≃ ((ι → R) × R) := {
      toFun p := (Function.update p.1 i p.2, p.1 i)
      invFun p := (Function.update p.1 i p.2, p.1 i)
      left_inv p := by
        rcases p with ⟨x,u⟩
        simp
      right_inv p := by
        rcases p with ⟨x,u⟩
        simp }
    rw [← mean_prod (fun p : (ι → R) × R => f (Function.update p.1 i p.2) ^ 2),
      show (𝔼 x : ι → R, f x ^ 2) =
        (𝔼 p : (ι → R) × R, f p.1 ^ 2) by simp [mean_prod]]
    exact Fintype.expect_equiv e _ _ (fun _ => rfl)
  have hc : (𝔼 x : ι → R, 𝔼 u : R, f x * f (Function.update x i u)) =
      energy (univ.erase i) f := by
    simp_rw [← mul_expect, ← hp]
    rw [energy_resampling_pair]
    simp_rw [← mul_expect, ← posterior_splice]
  have hc2 : (𝔼 x : ι → R, 𝔼 u : R, 2 * (f x * f (Function.update x i u))) =
      2 * energy (univ.erase i) f := by
    simp_rw [← mul_expect (s := univ) (a := (2 : ℝ))]
    rw [hc]
  have hu : energy univ f = 𝔼 x, f x ^ 2 := by
    have he (x y : ι → R) : splice univ x y = x := by funext i; simp [splice]
    simp [energy, revealEval, posterior_splice, he]
  have hs : (𝔼 x : ι → R, 𝔼 u : R, (f x - f (Function.update x i u)) ^ 2) =
      2 * (energy univ f - energy (univ.erase i) f) := by
    simp_rw [sub_sq, mul_assoc, expect_add_distrib, expect_sub_distrib]
    rw [hc2, hswap, hu]
    simp
    ring
  rw [hs]
  ring

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.degreeMoment_one_complements
#print axioms Affine.FiniteAlphabet.complement_energy_difference
