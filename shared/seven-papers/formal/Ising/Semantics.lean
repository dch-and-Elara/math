import Ising.Radius

namespace Ising

open Finset
open scoped BigOperators

variable {Ω A : Type*} [Fintype Ω] [DecidableEq A]

lemma Law.project_preserves_mean (μ : Law Ω) (r : Ω → A) (hm : ∀ s, 0 < μ.mass s)
    (f : Ω → ℝ) : μ.mean (μ.project r f) = μ.mean f := by
  have h := μ.project_symm r hm (fun _ ↦ 1) f
  rw [μ.project_reproduces r hm (fun _ ↦ 1) (fun _ _ _ ↦ rfl)] at h
  simpa only [one_mul, mul_one] using h

lemma Law.project_sub_const (μ : Law Ω) (r : Ω → A) (hm : ∀ s, 0 < μ.mass s)
    (f : Ω → ℝ) (c : ℝ) (s : Ω) :
    μ.project r (fun t ↦ f t - c) s = μ.project r f s - c := by
  rw [μ.project_eq_given r _ s (hm s), μ.project_eq_given r f s (hm s),
    Law.mean_sub, Law.mean_const]

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {B : Finset V} {η : Config V}

theorem clue_eq_variance_ratio (μ : Law (State B η)) (hm : ∀ s, 0 < μ.mass s)
    (f : State B η → ℝ) (U : Finset V) :
    clue μ f U = variance μ (μ.project (observe U) f) / variance μ f := by
  unfold clue variance center
  simp only [μ.project_sub_const _ hm, μ.project_preserves_mean _ hm]

theorem positive_variance_of_nonconstant (μ : Law (State B η)) (hm : ∀ s, 0 < μ.mass s)
    (f : State B η → ℝ) (hf : ∃ s t, f s ≠ f t) : 0 < variance μ f := by
  classical
  obtain ⟨s, t, hst⟩ := hf
  have he : ∃ u, center μ f u ≠ 0 := by
    by_contra! c
    exact hst ((sub_eq_zero.mp (c s)).trans (sub_eq_zero.mp (c t)).symm)
  obtain ⟨u, hu⟩ := he
  exact (mul_pos (hm u) (sq_pos_of_ne_zero hu)).trans_le
    (single_le_sum (fun v _ ↦ mul_nonneg (μ.nonneg v) (sq_nonneg _)) (mem_univ u))

noncomputable def maxReveal (q : Law (Finset V)) : ℝ := by
  classical
  exact (insert 0 (univ.image (reveal q))).max' ⟨0, mem_insert_self _ _⟩

lemma maxReveal_nonneg (q : Law (Finset V)) : 0 ≤ maxReveal q := by
  classical
  exact le_max' _ _ (mem_insert_self _ _)

lemma reveal_le_maxReveal (q : Law (Finset V)) (x : V) : reveal q x ≤ maxReveal q := by
  classical
  exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ x)))

lemma maxReveal_le (q : Law (Finset V)) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ x, reveal q x ≤ δ) :
    maxReveal q ≤ δ := by
  classical
  apply max'_le
  intro a ha
  rcases mem_insert.mp ha with ha | ha
  · simpa [ha] using hδ
  · obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    exact h x

theorem ising_max_reveal_clue (J : Interaction V) (hd : DSS J) (hc : MonotoneBoundaryCoupling J)
    (g : V → ℝ) (q : Law (Finset V)) (f : State B η → ℝ) :
    jointClue (gibbs J g B η) q f ≤ min 1 (maxReveal q * matrixNorm (correlationMatrix J)) :=
  ising_delta_clue J hd hc g q f (maxReveal_nonneg q) (reveal_le_maxReveal q)

end Ising
