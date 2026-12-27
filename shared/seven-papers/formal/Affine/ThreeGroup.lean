import Affine.FactorEnergy
import Affine.ProductBoundary
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

open scoped BigOperators
open Finset
set_option linter.unusedSectionVars false

namespace Affine.FiniteAlphabet

variable {R : Type*} [Fintype R] [Nonempty R]

def tripleEquiv (R : Type*) : (Fin 3 → R) ≃ R × R × R where
  toFun x := (x 0,x 1,x 2)
  invFun p := Fin.cases p.1 (pairVec p.2.1 p.2.2)
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

abbrev tripleVec (a b c : R) : Fin 3 → R := (tripleEquiv R).symm (a,b,c)

@[simp] theorem tripleVec_zero (a b c : R) : tripleVec a b c 0 = a := rfl
@[simp] theorem tripleVec_one (a b c : R) : tripleVec a b c 1 = b := rfl
@[simp] theorem tripleVec_two (a b c : R) : tripleVec a b c 2 = c := rfl

theorem mean_triple_vec (f : (Fin 3 → R) → ℝ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 b, 𝔼 c, f (tripleVec a b c) := by
  calc
    _ = 𝔼 p : R × R × R, f (tripleVec p.1 p.2.1 p.2.2) :=
      Fintype.expect_equiv (tripleEquiv R) _ _ (fun x => by
        change f x = f ((tripleEquiv R).symm ((tripleEquiv R) x))
        simp)
    _ = _ := by
      rw [mean_prod]
      exact expect_congr rfl fun a _ => mean_prod (fun p : R × R => f (tripleVec a p.1 p.2))

noncomputable def retainMean (J : Finset (Fin 3)) (i : Fin 3) (f : R → ℝ) (x : Fin 3 → R) :=
  if i ∈ J then f (x i) else 𝔼 a, f a

theorem posterior_triple_product (J : Finset (Fin 3)) (a b c : R → ℝ) (x : Fin 3 → R) :
    posterior J (fun y => a (y 0) * b (y 1) * c (y 2)) x =
      retainMean J 0 a x * retainMean J 1 b x * retainMean J 2 c x := by
  rw [posterior_splice, mean_triple_vec]
  simp only [splice, tripleVec_zero, tripleVec_one, tripleVec_two]
  have he (i : Fin 3) (f : R → ℝ) : (𝔼 y, f (if i ∈ J then x i else y)) = retainMean J i f x := by
    by_cases h : i ∈ J <;> simp [retainMean,h]
  simp_rw [← mul_expect, he, ← expect_mul]
  rw [← Fintype.expect_mul_expect (fun z => a (if 0 ∈ J then x 0 else z))
    (fun z => b (if 1 ∈ J then x 1 else z)), he, he]

private theorem univ_three_masks :
    (univ : Finset (Finset (Fin 3))) = {∅,{0},{1},{2},{0,1},{0,2},{1,2},univ} := by decide

theorem three_masks_sum (F : Finset (Fin 3) → ℝ) :
    (∑ J, F J) = F ∅ + F {0} + F {1} + F {2} + F {0,1} + F {0,2} + F {1,2} + F univ := by
  rw [univ_three_masks]
  have h0 : (∅ : Finset (Fin 3)) ∉ ({ {0},{1},{2},{0,1},{0,2},{1,2},univ } : Finset (Finset (Fin 3))) := by decide
  have h1 : ({0} : Finset (Fin 3)) ∉ ({ {1},{2},{0,1},{0,2},{1,2},univ } : Finset (Finset (Fin 3))) := by decide
  have h2 : ({1} : Finset (Fin 3)) ∉ ({ {2},{0,1},{0,2},{1,2},univ } : Finset (Finset (Fin 3))) := by decide
  have h3 : ({2} : Finset (Fin 3)) ∉ ({ {0,1},{0,2},{1,2},univ } : Finset (Finset (Fin 3))) := by decide
  have h4 : ({0,1} : Finset (Fin 3)) ∉ ({ {0,2},{1,2},univ } : Finset (Finset (Fin 3))) := by decide
  have h5 : ({0,2} : Finset (Fin 3)) ∉ ({ {1,2},univ } : Finset (Finset (Fin 3))) := by decide
  have h6 : ({1,2} : Finset (Fin 3)) ∉ ({univ} : Finset (Finset (Fin 3))) := by decide
  rw [sum_insert h0,sum_insert h1,sum_insert h2,sum_insert h3,sum_insert h4,sum_insert h5,
    sum_insert h6,sum_singleton]
  ring

theorem grouped_three_differences (f g : (Fin 3 → R) → ℝ) (δ : ℝ)
    (h0 : energy ∅ g = energy ∅ f) (h3 : energy univ g = energy univ f)
    (h1 : (energy {0} g + energy {1} g + energy {2} g) -
      (energy {0} f + energy {1} f + energy {2} f) = δ)
    (h2 : energy {0,1} g + energy {0,2} g + energy {1,2} g =
      energy {0,1} f + energy {0,2} f + energy {1,2} f) :
    (∀ ρ : ℝ, resamplingNoise ρ g - resamplingNoise ρ f = δ * ρ * (1-ρ)^2) ∧
    (∀ α : ℝ, degreeMoment α g - degreeMoment α f = δ * (1 - 2 * (2 : ℝ)^α + (3 : ℝ)^α)) := by
  have c₀₁ : ({0,1} : Finset (Fin 3)).card = 2 := by decide
  have c₀₂ : ({0,2} : Finset (Fin 3)).card = 2 := by decide
  have c₁₂ : ({1,2} : Finset (Fin 3)).card = 2 := by decide
  constructor
  · intro ρ
    simp only [resamplingNoise,three_masks_sum]
    simp [Affine.maskProb, Finset.card_compl, c₀₁,c₀₂,c₁₂,h0,h3]
    linear_combination (ρ * (1-ρ)^2) * h1 + (ρ^2 * (1-ρ)) * h2
  · intro α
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
    have hM₂ : m {0,1} + m {0,2} + m {1,2} = -2 * δ := by
      linarith only [sums 0 1 (by decide) em₂₀₁, sums 0 2 (by decide) em₂₀₂,
        sums 1 2 (by decide) em₂₁₂, hM₁, h2]
    have hM₃ : m univ = δ := by
      have h := hm univ
      rw [em₃,three_masks_sum,hM₀,h3,sub_self] at h
      linarith only [h,hM₁,hM₂]
    have h : degreeMoment α g - degreeMoment α f =
        ∑ J : Finset (Fin 3), (J.card : ℝ)^α * m J := by
      simp only [degreeMoment,Spectral.moment, ← sum_sub_distrib, ← mul_sub, m]
    rw [h,three_masks_sum]
    simp [c₀₁,c₀₂,c₁₂,hM₀,hM₃]
    linear_combination hM₁ + (2 : ℝ)^α * hM₂

theorem strict_concave_midpoint {α : ℝ} (hα : 0 < α) (ha : α < 1) :
    1 - 2 * (2 : ℝ)^α + (3 : ℝ)^α < 0 := by
  have h := (Real.strictConcaveOn_rpow hα ha).2
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) (show (3 : ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num : (1:ℝ) ≠ 3) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2+1/2=1)
  norm_num [smul_eq_mul] at h
  linarith only [h]

end Affine.FiniteAlphabet
