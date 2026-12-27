import Affine.ThreeGroup

open scoped BigOperators
open Finset

namespace Affine.FiniteAlphabet

set_option linter.unusedSectionVars false

variable {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [DecidableEq A] [DecidableEq B]

theorem indicator_mean (a : A) : (𝔼 x, pointIndicator a x) = (Fintype.card A : ℝ)⁻¹ := by
  simp [pointIndicator]

theorem boolean_square {X : Type*} {f : X → ℝ} (hf : BoolValued f) (x : X) :
    f x ^ 2 = f x := by rcases hf x with h|h <;> norm_num [h]

theorem indicator_cross_zero {a d : A} (had : a ≠ d) (x : A) :
    pointIndicator a x * pointIndicator d x = 0 := by
  by_cases h : x = a
  · subst x
    simp [pointIndicator,had]
  · simp [pointIndicator,h]

noncomputable def switchAmplitude (high low : A) (x : Fin 3 → A) : ℝ :=
  pointIndicator high (x 0) * pointIndicator high (x 1) * (1 - pointIndicator high (x 2)) +
  pointIndicator low (x 0) * pointIndicator high (x 1) * pointIndicator high (x 2)

noncomputable def switchBaseline (high low : A) (μ : ℝ) (x : Fin 3 → A) : ℝ :=
  pointIndicator high (x 2) * (1 - pointIndicator low (x 0)) + μ * switchAmplitude high low x

noncomputable def lexSwitch (high low : A) (b : B) (j : Fin 3) (x : Fin 3 → A × B) : ℝ :=
  factorSignal (switchBaseline high low (𝔼 v, pointIndicator b v)) (switchAmplitude high low)
    (fun v => pointIndicator b v - (𝔼 w, pointIndicator b w)) j x

theorem lexSwitch_apply (high low : A) (b : B) (j : Fin 3) (x : Fin 3 → A × B) :
    lexSwitch high low b j x =
    pointIndicator high (x 2).1 * (1 - pointIndicator low (x 0).1) +
      switchAmplitude high low (fun i => (x i).1) * pointIndicator b (x j).2 := by
  unfold lexSwitch factorSignal switchBaseline
  ring

private theorem switch_posterior (high low : A) (J : Finset (Fin 3)) (x : Fin 3 → A) :
    posterior J (switchAmplitude high low) x =
    retainMean J 0 (pointIndicator high) x * retainMean J 1 (pointIndicator high) x *
      retainMean J 2 (fun a => 1 - pointIndicator high a) x +
    retainMean J 0 (pointIndicator low) x * retainMean J 1 (pointIndicator high) x *
      retainMean J 2 (pointIndicator high) x := by
  unfold switchAmplitude
  have he (f g : (Fin 3 → A) → ℝ) :
      posterior J (fun y => f y + g y) x = posterior J f x + posterior J g x := by
    simp [posterior_splice,expect_add_distrib]
  rw [he,posterior_triple_product J (pointIndicator high) (pointIndicator high)
    (fun a => 1 - pointIndicator high a),posterior_triple_product]

theorem switch_amplitude_energies (high low : A) (h : high ≠ low) :
    let s := (Fintype.card A : ℝ)⁻¹
    energy {0} (switchAmplitude high low) = s^3 * ((1-s)^2 + s^2) ∧
    energy {1} (switchAmplitude high low) = s^3 ∧
    energy {0,2} (switchAmplitude high low) = s^3 ∧
    energy {1,2} (switchAmplitude high low) = s^3 := by
  let s := (Fintype.card A : ℝ)⁻¹
  let a := pointIndicator high
  let d := pointIndicator low
  have ha : (𝔼 x, a x) = s := indicator_mean high
  have hd : (𝔼 x, d x) = s := indicator_mean low
  have hs (x : A) : a x ^ 2 = a x := boolean_square (pointIndicator_bool high) x
  have hd2 (x : A) : d x ^ 2 = d x := boolean_square (pointIndicator_bool low) x
  have hcross (x : A) : a x * d x = 0 := indicator_cross_zero h x
  have mix (u v : ℝ) (x : A) : (u*a x + v*d x)^2 = u^2*a x + v^2*d x := by
    calc
      _ = u^2 * (a x)^2 + v^2 * (d x)^2 + 2*u*v*(a x*d x) := by ring
      _ = _ := by simp [hs,hd2,hcross]
  have mixmean (u v : ℝ) : (𝔼 x, (u*a x + v*d x)^2) = (u^2+v^2)*s := by
    simp_rw [mix, expect_add_distrib, ← mul_expect, ha, hd]
    ring
  have hcomp (x : A) : (1-a x)^2 + (a x)^2 = 1 := by
    rcases pointIndicator_bool high x with h₁|h₁ <;> norm_num [a,h₁]
  have p0 (x : Fin 3 → A) :
      posterior {0} (switchAmplitude high low) x = s * ((1-s) * a (x 0) + s * d (x 0)) := by
    rw [switch_posterior]
    simp [retainMean, expect_sub_distrib, indicator_mean, a,d,s]
    ring
  have p1 (x : Fin 3 → A) : posterior {1} (switchAmplitude high low) x = s*a (x 1) := by
    rw [switch_posterior]
    simp [retainMean, expect_sub_distrib, indicator_mean, a,s]
    ring
  have p02 (x : Fin 3 → A) :
      posterior {0,2} (switchAmplitude high low) x =
        s * ((1 - a (x 2)) * a (x 0) + a (x 2) * d (x 0)) := by
    rw [switch_posterior]
    simp [retainMean,← ha,a,d]
    ring
  have p12 (x : Fin 3 → A) : posterior {1,2} (switchAmplitude high low) x = s*a (x 1) := by
    rw [switch_posterior]
    simp [retainMean, indicator_mean, a,s]
    ring
  dsimp only
  change _ = s^3 * ((1-s)^2 + s^2) ∧ _ = s^3 ∧ _ = s^3 ∧ _ = s^3
  unfold energy revealEval
  simp only [p0,p1,p02,p12,mul_pow,← mul_expect]
  have hmix (u v : ℝ) (i : Fin 3) :
      (𝔼 x : Fin 3 → A, (u * a (x i) + v * d (x i))^2) = (u^2+v^2)*s :=
    (mean_coordinate i (fun t => (u*a t+v*d t)^2)).trans (mixmean u v)
  have hk : (𝔼 x : Fin 3 → A, ((1 - a (x 2)) * a (x 0) + a (x 2) * d (x 0))^2) = s := by
    rw [mean_triple_vec]
    simp only [tripleVec_zero,tripleVec_two,Fintype.expect_const]
    rw [expect_comm]
    simp [mixmean,hcomp]
  rw [hmix, hk]
  simp only [hs, mean_coordinate (1 : Fin 3) a, ha]
  constructor
  · ring
  · exact ⟨by ring, by ring, by ring⟩

theorem lexSwitch_comparisons (high low : A) (h : high ≠ low) [Nontrivial B] (b : B) :
    let f := lexSwitch high low b 0
    let g := lexSwitch high low b 1
    degreeMoment 1 f = degreeMoment 1 g ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → resamplingNoise ρ f < resamplingNoise ρ g) ∧
    (∀ α : ℝ, 0 < α → α < 1 → degreeMoment α g < degreeMoment α f) := by
  let f := lexSwitch high low b 0
  let g := lexSwitch high low b 1
  let H := switchBaseline high low (𝔼 v, pointIndicator b v)
  let k := switchAmplitude high low
  let c (v : B) := pointIndicator b v - (𝔼 w, pointIndicator b w)
  let v := uniformVariance (pointIndicator b)
  let s := (Fintype.card A : ℝ)⁻¹
  let δ := 2 * v * s^4 * (1-s)
  have hc : (𝔼 a, c a) = 0 := by simp [c,expect_sub_distrib]
  have hv : (𝔼 a, c a ^ 2) = v := by
    simp_rw [c, sub_sq, mul_assoc, expect_add_distrib, expect_sub_distrib,
      ← mul_expect, ← expect_mul, Fintype.expect_const]
    unfold v uniformVariance
    ring
  have hd (J : Finset (Fin 3)) :
      energy J g - energy J f =
        ((if (1 : Fin 3) ∈ J then 1 else 0) - (if (0 : Fin 3) ∈ J then 1 else 0)) *
          energy J k * v := by
    rw [← hv]
    exact signal_energy_difference H k c hc J 0 1
  obtain ⟨h0,h1,h02,h12⟩ := switch_amplitude_energies high low h
  change energy {0} k = s^3 * ((1-s)^2+s^2) at h0
  change energy {1} k = s^3 at h1
  change energy {0,2} k = s^3 at h02
  change energy {1,2} k = s^3 at h12
  have e0 : energy ∅ g = energy ∅ f := sub_eq_zero.mp (by simpa using hd ∅)
  have e3 : energy univ g = energy univ f := sub_eq_zero.mp (by simpa using hd univ)
  have e1 : (energy {0} g + energy {1} g + energy {2} g) -
      (energy {0} f + energy {1} f + energy {2} f) = δ := by
    have h₀ := hd {0}
    have h₁ := hd {1}
    have h₂ := hd {2}
    simp [h0,h1] at h₀ h₁ h₂
    unfold δ
    linear_combination h₀ + h₁ + h₂
  have e2 : energy {0,1} g + energy {0,2} g + energy {1,2} g =
      energy {0,1} f + energy {0,2} f + energy {1,2} f := by
    have h₀ := hd {0,1}
    have h₁ := hd {0,2}
    have h₂ := hd {1,2}
    simp [h02,h12] at h₀ h₁ h₂
    linear_combination h₀ + h₁ + h₂
  obtain ⟨hn,hm⟩ := grouped_three_differences f g δ e0 e3 e1 e2
  have hδ : 0 < δ := by
    have hcard : (1 : ℝ) < Fintype.card A := by
      exact_mod_cast (Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨high,low,h⟩⟩)
    have hs : 0 < s := by positivity
    have hs1 : s < 1 := inv_lt_one_of_one_lt₀ hcard
    have hv : 0 < v := pointIndicator_variance_pos b
    exact mul_pos (by positivity) (sub_pos.mpr hs1)
  change degreeMoment 1 f = degreeMoment 1 g ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · have h := hm 1
    norm_num at h
    linarith
  · intro ρ hρ hρ'
    apply sub_pos.mp
    rw [hn]
    exact mul_pos (mul_pos hδ hρ) (sq_pos_of_pos (sub_pos.mpr hρ'))
  · intro α ha ha'
    apply sub_neg.mp
    rw [hm]
    exact mul_neg_of_pos_of_neg hδ (strict_concave_midpoint ha ha')

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.lexSwitch_comparisons
