import Affine.ThreeGroup
open Finset Matrix
open scoped BigOperators
namespace Affine.FiniteAlphabet.High
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {p m : ℕ} [Fact p.Prime]

variable {K : Type*} [Fintype K] [Nonempty K]
/-- Two independently varying groups of proper masks, extending grouped_three_differences. -/
lemma grouped (f g : (Fin 3 → K) → ℝ) (δ ε α : ℝ)
    (h0 : energy ∅ g = energy ∅ f) (h3 : energy univ g = energy univ f)
    (h1 : (energy {0} g + energy {1} g + energy {2} g) -
      (energy {0} f + energy {1} f + energy {2} f) = δ)
    (h2 : (energy {0,1} g + energy {0,2} g + energy {1,2} g) -
      (energy {0,1} f + energy {0,2} f + energy {1,2} f) = ε) :
    degreeMoment α g - degreeMoment α f = δ * (1 - 2 * (2 : ℝ)^α + (3 : ℝ)^α) +
      ε * ((2:ℝ)^α - (3:ℝ)^α) := by
  have c₀₁ : ({0,1} : Finset (Fin 3)).card = 2 := by decide
  have c₀₂ : ({0,2} : Finset (Fin 3)).card = 2 := by decide
  have c₁₂ : ({1,2} : Finset (Fin 3)).card = 2 := by decide
  let m (J : Finset (Fin 3)) := supportMass g J - supportMass f J
  have hm (J : Finset (Fin 3)) :
      ∑ T ∈ Iic J, m T = energy J g - energy J f := by
    simp [m,sum_sub_distrib,sum_supportMass]
  have em₀ : Iic (∅ : Finset (Fin 3)) = {∅} := by ext; simp
  have em₃ : Iic (univ : Finset (Fin 3)) = univ := by ext; simp
  have em₁ (i : Fin 3) : Iic ({i} : Finset (Fin 3)) = {∅,{i}} := by
    ext J
    simp only [mem_Iic,mem_insert,mem_singleton]
    exact subset_singleton_iff
  have em₂₀₁ : Iic ({0,1} : Finset (Fin 3)) = {∅,{0},{1},{0,1}} := by decide
  have em₂₀₂ : Iic ({0,2} : Finset (Fin 3)) = {∅,{0},{2},{0,2}} := by decide
  have em₂₁₂ : Iic ({1,2} : Finset (Fin 3)) = {∅,{1},{2},{1,2}} := by decide
  have hM₀ : m ∅ = 0 := by simpa [em₀,h0] using hm ∅
  have hm₁ (i : Fin 3) := hm {i}
  simp [em₁,hM₀] at hm₁
  have hM₁ : m {0} + m {1} + m {2} = δ := by
    linarith only [h1,hm₁ 0,hm₁ 1,hm₁ 2]
  have sums (i j : Fin 3) (hij : i ≠ j) (he : Iic ({i,j} : Finset (Fin 3)) = {∅,{i},{j},{i,j}}) :
      m {i} + m {j} + m {i,j} = energy {i,j} g - energy {i,j} f := by
    have h := hm {i,j}
    have he₁ : ({i} : Finset (Fin 3)) ∉ ({ {j},{i,j} } : Finset (Finset (Fin 3))) := by
      have hneq : ({i} : Finset (Fin 3)) ≠ {i,j} := by
        intro hh
        have hmem : j ∈ ({i,j} : Finset (Fin 3)) := by simp
        rw [← hh,mem_singleton] at hmem
        exact hij hmem.symm
      simp [hij,hneq]
    have he₂ : ({j} : Finset (Fin 3)) ∉ ({ {i,j} } : Finset (Finset (Fin 3))) := by
      intro hh
      have hmem : i ∈ ({i,j} : Finset (Fin 3)) := mem_insert_self _ _
      rw [mem_singleton] at hh
      exact hij (by simpa [← hh] using hmem)
    rw [he,sum_insert (by simp),sum_insert he₁,sum_insert he₂,sum_singleton,hM₀,zero_add] at h
    linarith only [h]
  have hM₂ : m {0,1} + m {0,2} + m {1,2} = ε - 2 * δ := by
    linarith only [sums 0 1 (by decide) em₂₀₁, sums 0 2 (by decide) em₂₀₂,
      sums 1 2 (by decide) em₂₁₂, hM₁, h2]
  have hM₃ : m univ = δ - ε := by
    have h := hm univ
    rw [em₃,three_masks_sum,hM₀,h3,sub_self] at h
    linarith only [h,hM₁,hM₂]
  have h : degreeMoment α g - degreeMoment α f =
      ∑ J : Finset (Fin 3), (J.card : ℝ)^α * m J := by
    simp only [degreeMoment,Spectral.moment, ← sum_sub_distrib, ← mul_sub, m]
  rw [h,three_masks_sum]
  simp [c₀₁,c₀₂,c₁₂,hM₀,hM₃]
  linear_combination hM₁ + (2 : ℝ)^α * hM₂


def first (f : (Fin 3 → K) → ℝ) (x z : K) := 𝔼 y, f (tripleVec x y z)
def second (f : (Fin 3 → K) → ℝ) (y z : K) := 𝔼 x, f (tripleVec x y z)

def profile (H : K → K → ℝ) : ℝ × ℝ :=
  (𝔼 x, (𝔼 z, H x z)^2, 𝔼 x, 𝔼 z, (H x z)^2)

lemma first_energy (f : (Fin 3 → K) → ℝ) :
    profile (first f) = (energy {0} f, energy {0,2} f) := by
  have hs (x y : Fin 3 → K) : splice {0} x y = tripleVec (x 0) (y 1) (y 2) := by
    ext i; fin_cases i <;> rfl
  have ht (x y : Fin 3 → K) : splice {0,2} x y = tripleVec (x 0) (y 1) (x 2) := by
    ext i; fin_cases i <;> rfl
  have hp (x : K) : (𝔼 z, first f x z) = 𝔼 y, 𝔼 z, f (tripleVec x y z) := by
    unfold first; rw [expect_comm]
  apply Prod.ext
  · simp only [profile,hp,energy,revealEval,posterior_splice,hs]
    conv_rhs => rw [mean_triple_vec]
    simp_rw [mean_triple_vec (fun y => f (tripleVec _ (y 1) (y 2)))]
    simp
  · simp only [profile,first,energy,revealEval,posterior_splice,ht]
    conv_rhs => rw [mean_triple_vec]
    simp_rw [mean_triple_vec (fun y => f (tripleVec _ (y 1) _))]
    simp

lemma second_energy (f : (Fin 3 → K) → ℝ) :
    profile (second f) = (energy {1} f, energy {1,2} f) := by
  have hs (x y : Fin 3 → K) : splice {1} x y = tripleVec (y 0) (x 1) (y 2) := by
    ext i; fin_cases i <;> rfl
  have ht (x y : Fin 3 → K) : splice {1,2} x y = tripleVec (y 0) (x 1) (x 2) := by
    ext i; fin_cases i <;> rfl
  have hp (y : K) : (𝔼 z, second f y z) = 𝔼 x, 𝔼 z, f (tripleVec x y z) := by
    unfold second; rw [expect_comm]
  apply Prod.ext
  · simp only [profile,hp,energy,revealEval,posterior_splice,hs]
    conv_rhs => rw [mean_triple_vec]
    simp_rw [mean_triple_vec (fun y => f (tripleVec (y 0) _ (y 2)))]
    simp
  · simp only [profile,second,energy,revealEval,posterior_splice,ht]
    conv_rhs => rw [mean_triple_vec]
    simp_rw [mean_triple_vec (fun y => f (tripleVec (y 0) _ _))]
    simp

lemma invariant (e : Equiv.Perm (Fin 3 → K)) (f : (Fin 3 → K) → ℝ) (S : Finset (Fin 3))
    (he : ∀ x y, e (splice S x y) = splice S (e x) (e y)) :
    energy S (f ∘ e) = energy S f := by
  apply Fintype.expect_equiv e
  intro x
  rw [posterior_splice,posterior_splice]
  congr 1
  exact Fintype.expect_equiv e _ _ (fun y => congrArg f (he x y))

#print axioms grouped
end
end Affine.FiniteAlphabet.High
