import Affine.ProductBoundary

open scoped BigOperators
open Finset

namespace Affine.FiniteAlphabet

variable {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

noncomputable def rankProduct (u : A → ℝ) (v : B → ℝ) (x : Fin 2 → A × B) :=
  (u (x 0).1 + v (x 0).2) * (u (x 1).1 + v (x 1).2)

private theorem mean_add_square (u : A → ℝ) (z : ℝ) :
    (𝔼 a, (u a + z)^2) = (𝔼 a, u a ^ 2) + 2 * (𝔼 a, u a) * z + z^2 := by
  simp only [add_sq, expect_add_distrib, ← expect_mul, ← mul_expect, Fintype.expect_const]

theorem rankProduct_energy (u : A → ℝ) (v : B → ℝ) :
    let f := rankProduct u v
    let g := f ∘ swapSecond
    (energy {0} g + energy {1} g) - (energy {0} f + energy {1} f) =
      2 * uniformVariance u * uniformVariance v := by
  let f := rankProduct u v
  let g := f ∘ swapSecond
  let μ := (𝔼 x, u x) + (𝔼 y, v y)
  have hu (a : A) (b : B) :
      (𝔼 z, f (pairVec (a,b) z)) = (u a + v b) * μ := by
    simp only [f,rankProduct,pairVec_zero,pairVec_one,mean_prod,← mul_expect,expect_add_distrib,
      Fintype.expect_const,μ]
  have hv (a : A) (b : B) :
      (𝔼 z, g (pairVec (a,b) z)) = (u a + (𝔼 y, v y)) * ((𝔼 x, u x) + v b) := by
    simp only [g,f,Function.comp_apply,rankProduct,swapSecond_zero,swapSecond_one,pairVec_zero,
      pairVec_one,mean_prod,← expect_mul,← mul_expect,expect_add_distrib,Fintype.expect_const]
  have symmF (a b : A × B) : f (pairVec a b) = f (pairVec b a) := mul_comm _ _
  have symmG (a b : A × B) : g (pairVec a b) = g (pairVec b a) := mul_comm _ _
  have same (F : (Fin 2 → A × B) → ℝ)
      (hs : ∀ a b, F (pairVec a b) = F (pairVec b a)) :
      energy {1} F = energy {0} F := by
    rw [energy_two_right, energy_two_left]
    apply expect_congr rfl
    intro a _
    congr 1
    exact expect_congr rfl (fun b _ => hs b a)
  have ef : energy {0} f =
      ((𝔼 x, u x^2) + 2 * (𝔼 x, u x) * (𝔼 y, v y) + (𝔼 y, v y^2)) * μ^2 := by
    rw [energy_two_left,mean_prod,expect_comm]
    simp only [hu,mul_pow,← expect_mul,mean_add_square u,expect_add_distrib,
      Fintype.expect_const,← mul_expect]
  have eg : energy {0} g =
      (𝔼 a, (u a + (𝔼 y, v y))^2) * (𝔼 b, (v b + (𝔼 x, u x))^2) := by
    rw [energy_two_left,mean_prod]
    simp only [hv, mul_pow,← mul_expect,← expect_mul,add_comm (𝔼 x, u x)]
  change (energy {0} g + energy {1} g) - (energy {0} f + energy {1} f) = _
  rw [same f symmF,same g symmG,ef,eg,mean_add_square,mean_add_square]
  unfold uniformVariance μ
  ring

theorem rankProduct_differences [CommRing A] [CommRing B] (u : A → ℝ) (v : B → ℝ) :
    let f := rankProduct u v
    let g := f ∘ swapSecond
    let δ := 2 * uniformVariance u * uniformVariance v
    (∀ ρ, resamplingNoise ρ g - resamplingNoise ρ f = (ρ - ρ^2) * δ) ∧
    (∀ α, degreeMoment α f - degreeMoment α g = ((2:ℝ)^α - 1) * δ) := by
  let e := (swapSecondAddEquiv (A := A) (B := B)).toEquiv
  let f := rankProduct u v
  let g := f ∘ swapSecond
  have hm : (𝔼 x, f x) = 𝔼 x, g x := (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm
  have hq : (𝔼 x, f x ^ 2) = 𝔼 x, g x ^ 2 := (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm
  exact ⟨fun ρ => (noise_two_difference f g hm hq ρ).trans
    (congrArg (_ * ·) (rankProduct_energy u v)),
    fun α => (moment_two_difference f g hm hq α).trans
      (congrArg (_ * ·) (rankProduct_energy u v))⟩

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.rankProduct_energy
#print axioms Affine.FiniteAlphabet.rankProduct_differences
