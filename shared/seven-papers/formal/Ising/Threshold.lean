import Ising.Operator
import Ising.Moments

namespace Ising

open Finset
open scoped BigOperators

set_option maxHeartbeats 1000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {B : Finset V} {η : Config V}

noncomputable def threshold (t x : ℝ) : ℝ := if t ≤ x then 1 else -1

lemma threshold_boolean (t x : ℝ) : threshold t x = 1 ∨ threshold t x = -1 := by
  unfold threshold
  split <;> simp

lemma threshold_variance (μ : Law (State B η)) (f : State B η → ℝ) (t : ℝ) :
    variance μ (fun s ↦ threshold t (f s)) =
      4 * μ.prob (fun s ↦ t ≤ f s) * (1 - μ.prob (fun s ↦ t ≤ f s)) := by
  classical
  let F s := threshold t (f s)
  let p := μ.prob (fun s ↦ t ≤ f s)
  have hF (s : State B η) : F s = 2 * (if t ≤ f s then 1 else 0) - 1 := by
    by_cases h : t ≤ f s <;> norm_num [F, threshold, h]
  have hm : μ.mean F = 2 * p - 1 := by
    rw [funext hF, μ.mean_sub, μ.mean_smul, μ.mean_const]
    rfl
  have hsq s : (F s)^2 = 1 := by
    rcases threshold_boolean t (f s) with h | h <;> norm_num [F, h]
  have hcenter s : (F s - μ.mean F)^2 =
      (F s)^2 - (2 * μ.mean F) * F s + (μ.mean F)^2 := by ring
  change variance μ F = _
  unfold variance center
  simp_rw [hcenter, μ.mean_add, μ.mean_sub, hsq, μ.mean_const, μ.mean_smul, hm]
  change 1 - (2 * (2*p-1)) * (2*p-1) + (2*p-1)^2 = 4*p*(1-p)
  ring

lemma threshold_point_error (t x y : ℝ) {b : ℝ} (hb : 0 < b) :
    (threshold t x - threshold t y)^2 ≤
      4 * ((if |x - t| ≤ b then 1 else 0) + (y-x)^2 / b^2) := by
  unfold threshold
  have hsq : 0 ≤ (y-x)^2 / b^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hband : |x - t| ≤ b
  · by_cases hx : t ≤ x <;> by_cases hy : t ≤ y <;> simp [hband, hx, hy] <;> linarith
  · have hc (hxy : b ≤ |y-x|) : 1 ≤ (y-x)^2 / b^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hb)).mpr
      simpa only [one_mul, sq_abs] using (sq_le_sq₀ hb.le (abs_nonneg _)).mpr hxy
    by_cases hx : t ≤ x
    · by_cases hy : t ≤ y
      · simp [hx, hy, hband, hsq]
      · have hxs : 0 ≤ x-t := sub_nonneg.mpr hx
        have hys : y-x ≤ 0 := by linarith
        rw [abs_of_nonneg hxs] at hband
        have hh := hc (by rw [abs_of_nonpos hys]; linarith)
        have hband' : ¬ |x-t| ≤ b := by rwa [abs_of_nonneg hxs]
        simp [hx, hy, hband'] <;> linarith
    · by_cases hy : t ≤ y
      · have hxs : x-t ≤ 0 := by linarith
        have hys : 0 ≤ y-x := by linarith
        rw [abs_of_nonpos hxs] at hband
        have hh := hc (by rw [abs_of_nonneg hys]; linarith)
        have hband' : ¬ |x-t| ≤ b := by rwa [abs_of_nonpos hxs]
        simp [hx, hy, hband'] <;> linarith
      · simp [hx, hy, hband, hsq]

lemma project_optimal (μ : Law (State B η)) (hm : ∀ s, 0 < μ.mass s)
    (U : Finset V) (f h : State B η → ℝ)
    (hObs : ∀ s t, observe U s = observe U t → h s = h t) :
    μ.mean (fun s ↦ f s ^ 2) - μ.mean (fun s ↦ (μ.project (observe U) f s)^2) ≤
      μ.mean (fun s ↦ (f s - h s)^2) := by
  let P := μ.project (observe U) f
  have hh : μ.mean (fun s ↦ f s * h s) = μ.mean (fun s ↦ P s * h s) := by
    have hh' := μ.project_symm (observe U) hm f h
    rw [μ.project_reproduces _ hm h hObs] at hh'
    simpa only [P, mul_comm (h _)] using hh'
  have hdiff (a b : State B η → ℝ) :
      μ.mean (fun s ↦ (a s - b s)^2) =
        μ.mean (fun s ↦ (a s)^2) - 2 * μ.mean (fun s ↦ a s * b s) +
          μ.mean (fun s ↦ (b s)^2) := by
    calc
      _ = μ.mean (fun s ↦ (a s)^2 - 2 * (a s * b s) + (b s)^2) := by
        apply congrArg μ.mean
        funext s
        ring
      _ = _ := by rw [μ.mean_add, μ.mean_sub, μ.mean_smul]
  have hn : 0 ≤ μ.mean (fun s ↦ (P s - h s)^2) := μ.mean_nonneg fun _ ↦ sq_nonneg _
  rw [hdiff, ← hh] at hn
  rw [hdiff]
  linarith only [hn]

lemma variance_mul_jointClue (μ : Law (State B η)) (q : Law (Finset V))
    (f : State B η → ℝ) (hv : 0 < variance μ f) :
    variance μ f * jointClue μ q f =
      q.mean (fun U ↦ μ.mean (fun s ↦ (μ.project (observe U) (center μ f) s)^2)) := by
  unfold jointClue
  rw [← q.mean_smul]
  apply congrArg q.mean
  funext U
  unfold clue
  field_simp

/-- Any sampled predictor gives a lower bound on expected explained variance. -/
theorem prediction_lower (μ : Law (State B η)) (hm : ∀ s, 0 < μ.mass s)
    (q : Law (Finset V)) (f : State B η → ℝ) (h : Finset V → State B η → ℝ)
    (hObs : ∀ U s t, observe U s = observe U t → h U s = h U t) (hv : 0 < variance μ f) :
    1 - q.mean (fun U ↦ μ.mean (fun s ↦ (f s - h U s)^2)) / variance μ f ≤ jointClue μ q f := by
  have hpoint U : variance μ f - μ.mean (fun s ↦ (μ.project (observe U) (center μ f) s)^2) ≤
      μ.mean (fun s ↦ (f s - h U s)^2) := by
    have hh := project_optimal μ hm U (center μ f) (fun s ↦ h U s - μ.mean f)
      (fun s t he ↦ by rw [hObs U s t he])
    simpa only [variance, center, sub_sub_sub_cancel_right] using hh
  have hi := q.mean_mono hpoint
  rw [q.mean_sub, q.mean_const, ← variance_mul_jointClue μ q f hv] at hi
  apply le_of_mul_le_mul_right _ hv
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hv.ne', mul_comm (jointClue μ q f)]
  linarith only [hi]

end Ising
