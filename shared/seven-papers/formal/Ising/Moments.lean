import Ising.Finite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Ising.Law

open Finset
open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

lemma mean_add (μ : Law Ω) (f g : Ω → ℝ) :
    μ.mean (fun s ↦ f s + g s) = μ.mean f + μ.mean g := by
  simp [mean, Finset.mul_sum, mul_add, sum_add_distrib]

lemma mean_sum {I : Type*} [Fintype I] (μ : Law Ω) (f : I → Ω → ℝ) :
    μ.mean (fun s ↦ ∑ i, f i s) = ∑ i, μ.mean (f i) := by
  simp_rw [mean, mul_sum]
  exact sum_comm

lemma mean_nonneg (μ : Law Ω) {f : Ω → ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ μ.mean f :=
  sum_nonneg fun s _ ↦ mul_nonneg (μ.nonneg s) (h s)

noncomputable def prob (μ : Law Ω) (P : Ω → Prop) : ℝ := by
  classical
  exact μ.mean (fun s ↦ if P s then 1 else 0)

lemma prob_nonneg (μ : Law Ω) (P : Ω → Prop) : 0 ≤ μ.prob P := by
  classical
  exact μ.mean_nonneg (fun s ↦ by by_cases h : P s <;> simp [h])

lemma prob_mono (μ : Law Ω) {P Q : Ω → Prop} (h : ∀ s, P s → Q s) :
    μ.prob P ≤ μ.prob Q := by
  classical
  apply μ.mean_mono
  intro s
  by_cases hs : P s
  · simp [hs, h s hs]
  · by_cases ht : Q s <;> simp [hs, ht]

lemma prob_compl (μ : Law Ω) (P : Ω → Prop) :
    μ.prob (fun s ↦ ¬ P s) = 1 - μ.prob P := by
  classical
  unfold prob
  calc
    _ = μ.mean (fun s ↦ 1 - if P s then 1 else 0) := by
      apply congrArg μ.mean
      funext s
      by_cases h : P s <;> simp [h]
    _ = _ := by rw [μ.mean_sub, μ.mean_const]

lemma prob_or_disjoint (μ : Law Ω) (P Q : Ω → Prop) (h : ∀ s, P s → ¬Q s) :
    μ.prob (fun s ↦ P s ∨ Q s) = μ.prob P + μ.prob Q := by
  classical
  unfold prob
  rw [← μ.mean_add]
  apply congrArg μ.mean
  funext s
  by_cases hp : P s
  · simp [hp, h s hp]
  · simp [hp]

/-- A finite weighted Paley–Zygmund calculation at one quarter of the
second moment. No continuity of the spin law is required. -/
theorem paley_quarter (μ : Law Ω) (f : Ω → ℝ) {v : ℝ} (hv : 0 < v)
    (h2 : μ.mean (fun s ↦ (f s)^2) = v) (h4 : μ.mean (fun s ↦ (f s)^4) ≤ 3 * v^2) :
    3/16 ≤ μ.prob (fun s ↦ Real.sqrt v / 2 ≤ |f s|) := by
  classical
  let P s := Real.sqrt v / 2 ≤ |f s|
  let X s := if P s then (f s)^2 else 0
  have hX : 3/4 * v ≤ μ.mean X := by
    have hp s : (f s)^2 ≤ X s + v / 4 := by
      by_cases h : P s
      · simp [X, h, div_nonneg hv.le (by norm_num : (0 : ℝ) ≤ 4)]
      · have hs : |f s| ≤ Real.sqrt v / 2 := le_of_lt (lt_of_not_ge h)
        have he := (sq_le_sq₀ (abs_nonneg _) (div_nonneg (Real.sqrt_nonneg v) (by norm_num))).mpr hs
        rw [sq_abs, div_pow, Real.sq_sqrt hv.le] at he
        simpa [X, h, show (2 : ℝ)^2 = 4 by norm_num] using he
    have hh := μ.mean_mono hp
    rw [μ.mean_add, μ.mean_const, h2] at hh
    linarith
  have hc : (μ.mean X)^2 ≤ μ.prob P * μ.mean (fun s ↦ (f s)^4) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun s _ ↦ mul_nonneg (μ.nonneg s) (by by_cases h : P s <;> simp [h]))
      (fun s _ ↦ mul_nonneg (μ.nonneg s) (by dsimp only; positivity)) ?_
    intro s _
    by_cases h : P s <;> simp [X, h] <;> ring_nf <;> exact le_rfl
  have hc' := hc.trans (mul_le_mul_of_nonneg_left h4 (μ.prob_nonneg P))
  have hs : (3/4 * v)^2 ≤ (μ.mean X)^2 := (sq_le_sq₀ (by positivity) (by linarith)).mpr hX
  by_contra! h
  have hh := mul_lt_mul_of_pos_right h (show 0 < 3 * v^2 by positivity)
  nlinarith only [hs.trans hc', hh]

theorem some_small_band (μ : Law Ω) (f : Ω → ℝ) {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 0 < d) :
    ∃ i : Fin m, μ.prob (fun s ↦ |f s - d * (i.val : ℝ)| ≤ d / 3) ≤ 1 / (m : ℝ) := by
  classical
  let P (i : Fin m) (s : Ω) := |f s - d * (i.val : ℝ)| ≤ d / 3
  have hdis s (i j : Fin m) (hi : P i s) (hj : P j s) : i = j := by
    wlog hij : i.val ≤ j.val generalizing i j
    · exact (this j i hj hi (by omega)).symm
    by_contra hne
    have hlt : i.val + 1 ≤ j.val := by
      have hne' : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
      omega
    have hc : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
    have hd' := mul_le_mul_of_nonneg_left hc hd.le
    have hi' := (abs_le.mp hi).2
    have hj' := (abs_le.mp hj).1
    linarith only [hd', hi', hj', hd]
  have hmass : ∑ i : Fin m, μ.prob (P i) ≤ 1 := by
    classical
    unfold prob
    rw [← μ.mean_sum]
    apply le_trans _ (μ.mean_const 1).le
    apply μ.mean_mono
    intro s
    by_cases h : ∃ i, P i s
    · obtain ⟨i, hi⟩ := h
      rw [sum_eq_single i]
      · simp [hi]
      · intro j _ hj
        have hj' : ¬P j s := fun h ↦ hj (hdis s j i h hi)
        simp [hj']
      · simp
    · simp [not_exists.mp h]
  by_contra! h
  have hn : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  have hs := sum_lt_sum_of_nonempty hn (fun i _ ↦ h i)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : (∑ _i : Fin m, 1 / (m : ℝ)) = 1 := by
    simp [sum_const, nsmul_eq_mul, hm']
  linarith only [hs, hmass, he]

end Ising.Law
