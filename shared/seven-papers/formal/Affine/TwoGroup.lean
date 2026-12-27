import Affine.GroupedMoment

open scoped BigOperators
open Finset

namespace Affine.FiniteAlphabet

set_option linter.unusedSectionVars false

variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
variable [Nonempty R] [Nonempty A] [Nonempty B]

def pairEquiv (R : Type*) : (Fin 2 → R) ≃ R × R where
  toFun x := (x 0,x 1)
  invFun p := Fin.cases p.1 (fun _ => p.2)
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

abbrev pairVec (a b : R) : Fin 2 → R := (pairEquiv R).symm (a,b)

@[simp] theorem pairVec_zero (a b : R) : pairVec a b 0 = a := rfl
@[simp] theorem pairVec_one (a b : R) : pairVec a b 1 = b := rfl

theorem mean_pair_vec (f : (Fin 2 → R) → ℝ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 b, f (pairVec a b) := by
  rw [← mean_prod (fun p : R × R => f (pairVec p.1 p.2))]
  exact Fintype.expect_equiv (pairEquiv R) _ _ (fun x => by
    change f x = f ((pairEquiv R).symm ((pairEquiv R) x))
    simp)

theorem energy_two_left (f : (Fin 2 → R) → ℝ) :
    energy {0} f = 𝔼 a, (𝔼 b, f (pairVec a b))^2 := by
  unfold energy revealEval
  simp_rw [posterior_singleton_update]
  have he (x y : Fin 2 → R) : Function.update y 0 (x 0) = pairVec (x 0) (y 1) := by
    funext i
    fin_cases i <;> simp
  simp_rw [he]
  simp_rw [mean_pair_vec, pairVec_zero, pairVec_one, Fintype.expect_const]

theorem energy_two_right (f : (Fin 2 → R) → ℝ) :
    energy {1} f = 𝔼 b, (𝔼 a, f (pairVec a b))^2 := by
  unfold energy revealEval
  simp_rw [posterior_singleton_update]
  have he (x y : Fin 2 → R) : Function.update y 1 (x 1) = pairVec (y 0) (x 1) := by
    funext i
    fin_cases i <;> simp
  simp_rw [he]
  simp_rw [mean_pair_vec, pairVec_zero, pairVec_one, Fintype.expect_const]

private theorem all_two_masks (s : Finset (Fin 2)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = univ := by
  by_cases h0 : 0 ∈ s <;> by_cases h1 : 1 ∈ s
  · right; right; right
    ext i
    fin_cases i <;> simpa
  · right; left
    ext i
    fin_cases i <;> simpa
  · right; right; left
    ext i
    fin_cases i <;> simpa
  · left
    ext i
    fin_cases i <;> simpa

private theorem univ_two_masks :
    (univ : Finset (Finset (Fin 2))) = {∅,{0},{1},univ} := by
  ext s
  simpa only [mem_univ, true_iff, mem_insert, mem_singleton] using all_two_masks s

private theorem two_masks_sum (F : Finset (Fin 2) → ℝ) :
    (∑ J, F J) = F ∅ + F {0} + F {1} + F univ := by
  rw [univ_two_masks]
  have h0 : (∅ : Finset (Fin 2)) ∉ ({ {0}, {1}, univ } : Finset (Finset (Fin 2))) := by decide
  have h1 : ({0} : Finset (Fin 2)) ∉ ({ {1}, univ } : Finset (Finset (Fin 2))) := by decide
  have h2 : ({1} : Finset (Fin 2)) ∉ ({univ} : Finset (Finset (Fin 2))) := by decide
  rw [sum_insert h0, sum_insert h1, sum_insert h2, sum_singleton]
  ring

private theorem energy_two_univ (f : (Fin 2 → R) → ℝ) :
    energy univ f = 𝔼 x, f x ^ 2 := by
  have h (x y : Fin 2 → R) : splice univ x y = x := by funext i; simp [splice]
  simp [energy, revealEval, posterior_splice, h]

private theorem energy_two_empty (f : (Fin 2 → R) → ℝ) :
    energy ∅ f = (𝔼 x, f x)^2 := by
  have h (x y : Fin 2 → R) : splice ∅ x y = y := by funext i; simp [splice]
  simp [energy, revealEval, posterior_splice, h]

theorem noise_two_difference (f g : (Fin 2 → R) → ℝ)
    (hm : (𝔼 x, f x) = 𝔼 x, g x) (hq : (𝔼 x, f x ^ 2) = 𝔼 x, g x ^ 2) (ρ : ℝ) :
    resamplingNoise ρ g - resamplingNoise ρ f =
      (ρ - ρ ^ 2) * ((energy {0} g + energy {1} g) - (energy {0} f + energy {1} f)) := by
  simp only [resamplingNoise, two_masks_sum]
  simp [Affine.maskProb, Finset.card_compl, energy_two_univ, energy_two_empty, hm, hq]
  ring

private theorem mass_two_singleton (i : Fin 2) (f : (Fin 2 → R) → ℝ) :
    supportMass f {i} = energy {i} f - energy ∅ f := by
  have hi : Iic ({i} : Finset (Fin 2)) = {∅,{i}} := by
    ext J
    simp only [mem_Iic, mem_insert, mem_singleton]
    exact subset_singleton_iff
  have h0 : Iic (∅ : Finset (Fin 2)) = {∅} := by ext J; simp [mem_Iic]
  have hempty := sum_supportMass (∅ : Finset (Fin 2)) f
  rw [h0, sum_singleton] at hempty
  have h := sum_supportMass ({i} : Finset (Fin 2)) f
  rw [hi, sum_insert (by simp), sum_singleton, hempty] at h
  linarith

theorem firstLevel_two (f : (Fin 2 → R) → ℝ) :
    firstLevel f = energy {0} f + energy {1} f - 2 * energy ∅ f := by
  rw [firstLevel, Fin.sum_univ_two, mass_two_singleton, mass_two_singleton]
  ring

theorem moment_two_difference (f g : (Fin 2 → R) → ℝ)
    (hm : (𝔼 x, f x) = 𝔼 x, g x) (hq : (𝔼 x, f x ^ 2) = 𝔼 x, g x ^ 2) (α : ℝ) :
    degreeMoment α f - degreeMoment α g =
      ((2 : ℝ) ^ α - 1) * ((energy {0} g + energy {1} g) - (energy {0} f + energy {1} f)) := by
  have ht (h : (Fin 2 → R) → ℝ) :
      supportMass h ∅ + supportMass h {0} + supportMass h {1} + supportMass h univ =
        𝔼 x, h x ^ 2 := by
    have hs := sum_supportMass (univ : Finset (Fin 2)) h
    rw [show Iic (univ : Finset (Fin 2)) = univ by ext; simp, two_masks_sum, energy_two_univ] at hs
    exact hs
  have h0 (h : (Fin 2 → R) → ℝ) : supportMass h ∅ = energy ∅ h := by
    have hs := sum_supportMass (∅ : Finset (Fin 2)) h
    have he : Iic (∅ : Finset (Fin 2)) = {∅} := by ext; simp
    simpa [he] using hs
  have hu (h : (Fin 2 → R) → ℝ) :
      supportMass h univ = (𝔼 x, h x ^ 2) - energy {0} h - energy {1} h + energy ∅ h := by
    linarith only [ht h, h0 h, mass_two_singleton (0 : Fin 2) h, mass_two_singleton (1 : Fin 2) h]
  simp only [degreeMoment, Spectral.moment, two_masks_sum]
  simp [hu, h0, mass_two_singleton, energy_two_empty, hm, hq]
  ring

/-- Two independent factor functions in distinct groups, and after regrouping. -/
def splitProduct (a : A → ℝ) (b : B → ℝ) (x : Fin 2 → A × B) : ℝ := a (x 0).1 * b (x 1).2

def joinedProduct (a : A → ℝ) (b : B → ℝ) (x : Fin 2 → A × B) : ℝ := a (x 0).1 * b (x 0).2

noncomputable def uniformVariance (f : R → ℝ) := (𝔼 x, f x ^ 2) - (𝔼 x, f x) ^ 2

theorem two_group_split_joined (a : A → ℝ) (b : B → ℝ) :
    (𝔼 x, splitProduct a b x) = (𝔼 x, joinedProduct a b x) ∧
    (𝔼 x, splitProduct a b x ^ 2) = (𝔼 x, joinedProduct a b x ^ 2) ∧
    (energy {0} (joinedProduct a b) + energy {1} (joinedProduct a b)) -
      (energy {0} (splitProduct a b) + energy {1} (splitProduct a b)) =
      uniformVariance a * uniformVariance b := by
  simp only [energy_two_left, energy_two_right, mean_pair_vec, splitProduct, joinedProduct,
    pairVec_zero, pairVec_one, mul_pow]
  simp_rw [← mul_expect, ← expect_mul, Finset.expect_const univ_nonempty]
  simp_rw [mean_prod]
  simp_rw [← mul_expect, ← expect_mul, Finset.expect_const univ_nonempty]
  refine ⟨trivial,trivial,?_⟩
  unfold uniformVariance
  simp only [mul_pow]
  rw [← Fintype.expect_mul_expect (fun i => a i ^ 2) (fun i => b i ^ 2),
    ← Finset.expect_mul univ (fun i => a i ^ 2) ((𝔼 i, b i) ^ 2),
    ← Finset.mul_expect univ (fun i => b i ^ 2) ((𝔼 i, a i) ^ 2)]
  ring

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.two_group_split_joined
#print axioms Affine.FiniteAlphabet.moment_two_difference
