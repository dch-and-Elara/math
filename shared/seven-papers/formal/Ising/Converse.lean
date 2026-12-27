import Ising.ConverseMoments
import Ising.Threshold
import Ising.Bernoulli

namespace Ising

open Finset
open scoped BigOperators

set_option maxHeartbeats 1400000

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem bernoulli_reveal (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) (i : V) :
    reveal (bernoulliMask p hp h1) i = p := by
  have hh := bernoulli_site_mean p hp h1 i (fun b ↦ if b then (1 : ℝ) else 0)
  simpa [reveal] using hh

private lemma mean_swap {Ω I : Type*} [Fintype Ω] [Fintype I]
    (μ : Law Ω) (q : Law I) (F : I → Ω → ℝ) :
    q.mean (fun u ↦ μ.mean (F u)) = μ.mean (fun s ↦ q.mean (fun u ↦ F u s)) := by
  simp only [Law.mean, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro u _
  ring

private lemma thin_observed {B : Finset V} {η : Config V}
    (p : ℝ) (a : V → ℝ) (U : Finset V) (s t : State B η)
    (h : observe U s = observe U t) : thinEstimate p a U s.val = thinEstimate p a U t.val := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ U
  · simp only [ite_eq_left hi, (observe_eq_iff U s t).mp h i hi]
  · simp [hi]

/-- Quantitative nondegenerate Boolean reconstruction from a nonnegative unit
direction of large zero-field variance. A finite separated grid selects the
threshold and handles atoms, including ties. -/
theorem boolean_from_direction (J : Interaction V) (hL : Lebowitz J)
    (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) (ha2 : ∑ i, (a i)^2 = 1)
    (v : ℝ) (hv : 0 < v) (hV : quad (correlationMatrix J) a = v)
    (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) (m : ℕ) (hm : 0 < m) :
    ∃ f : State (∅ : Finset V) (fun _ ↦ false) → ℝ,
      (∀ s, f s = 1 ∨ f s = -1) ∧
      87/256 ≤ variance (zeroLaw J) f ∧
      1 - (1024/87) * (1 / (m : ℝ) + 144 * (m : ℝ)^2 * ((1-p)/p) / v) ≤
        jointClue (zeroLaw J) (bernoulliMask p hp.le h1) f := by
  classical
  let μ := zeroLaw J
  let q : Law (Finset V) := bernoulliMask p hp.le h1
  let F (s : State (∅ : Finset V) (fun _ ↦ false)) := linearSpin a s.val
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  let d := Real.sqrt v / (4 * (m : ℝ))
  have hd : 0 < d := div_pos (Real.sqrt_pos_of_pos hv) (by positivity)
  obtain ⟨i, hi⟩ := μ.some_small_band F hm hd
  let t := d * (i.val : ℝ)
  let b := d / 3
  have hb : 0 < b := by dsimp [b]; positivity
  have htn : 0 ≤ t := mul_nonneg hd.le (Nat.cast_nonneg _)
  have ht : t ≤ Real.sqrt v / 4 := by
    calc
      _ ≤ d * (m : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le) hd.le
      _ = _ := by dsimp [d]; field_simp
  let f s := threshold t (F s)
  let guess (U : Finset V) (s : State (∅ : Finset V) (fun _ ↦ false)) :=
    threshold t (thinEstimate p a U s.val)
  have hvar : 87/256 ≤ variance μ f := by
    obtain ⟨hu, hl⟩ := linearSpin_both_tails J hL ha hv hV
    let P (s : State (∅ : Finset V) (fun _ ↦ false)) := t ≤ F s
    have hpu : 3/32 ≤ μ.prob P := hu.trans (μ.prob_mono fun s hs ↦ by
      have hn := Real.sqrt_nonneg v
      change t ≤ F s
      change Real.sqrt v / 2 ≤ F s at hs
      linarith)
    have hpl : 3/32 ≤ 1 - μ.prob P := by
      rw [← μ.prob_compl]
      exact hl.trans (μ.prob_mono (fun s hs h' ↦ by
        change F s ≤ -(Real.sqrt v/2) at hs
        change t ≤ F s at h'
        have hpos := Real.sqrt_pos_of_pos hv
        linarith only [hs, h', htn, hpos]))
    rw [show f = (fun s ↦ threshold t (F s)) from rfl, threshold_variance]
    change 87/256 ≤ 4 * μ.prob P * (1-μ.prob P)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpu) (sub_nonneg.mpr hpl)]
  refine ⟨f, fun s ↦ threshold_boolean t (F s), hvar, ?_⟩
  · have hvf : 0 < variance μ f := (by norm_num : (0:ℝ) < 87/256).trans_le hvar
    have hc := prediction_lower μ (gibbs_pos J 0 ∅ _) q f guess
      (fun U s s' he ↦ congrArg (threshold t) (thin_observed p a U s s' he)) hvf
    apply le_trans _ hc
    let R := q.mean (fun U ↦ μ.mean (fun s ↦ (f s - guess U s)^2))
    let D := 1 / (m : ℝ) + 144 * (m : ℝ)^2 * ((1-p)/p) / v
    change 1 - (1024/87) * D ≤ 1 - R / variance μ f
    have htail (s : State (∅ : Finset V) (fun _ ↦ false)) :
        q.mean (fun U ↦ (f s - guess U s)^2) ≤
          4 * ((if |F s-t| ≤ b then 1 else 0) + ((1-p)/p) / b^2) := by
      apply (q.mean_mono (fun U ↦ threshold_point_error t (F s)
        (thinEstimate p a U s.val) hb)).trans
      simp only [q.mean_smul, q.mean_add, q.mean_const]
      simp only [div_eq_mul_inv, mul_comm _ (b^2)⁻¹, q.mean_smul]
      have herr : q.mean (fun U ↦ (thinEstimate p a U s.val - F s)^2) = ((1-p)/p) := by
        simpa only [q, F, linearSpin, ha2, mul_one] using bernoulli_mse p hp h1 a s.val
      rw [herr]
      rfl
    have he : R ≤ 4 * D := by
      unfold R
      rw [mean_swap]
      apply (μ.mean_mono htail).trans
      rw [μ.mean_smul, μ.mean_add, μ.mean_const]
      have hband : μ.mean (fun s ↦ if |F s-t| ≤ b then 1 else 0) ≤ 1 / (m : ℝ) := hi
      have hbsq : b^2 = v / (144 * (m : ℝ)^2) := by
        dsimp [b, d]
        rw [div_pow, div_pow, Real.sq_sqrt hv.le]
        field_simp <;> norm_num
      have hquot : ((1-p)/p) / b^2 = 144 * (m : ℝ)^2 * ((1-p)/p) / v := by
        rw [hbsq]
        field_simp
      rw [hquot]
      dsimp [D]
      linarith
    have hR : 0 ≤ R := q.mean_nonneg fun U ↦ μ.mean_nonneg fun s ↦ sq_nonneg _
    have hD : 0 ≤ D := by linarith
    apply sub_le_sub_left _ 1
    apply (div_le_iff₀ hvf).mpr
    have hcoeff : (1024/87 : ℝ) * D * (87/256) = 4 * D := by ring
    exact he.trans (hcoeff ▸ mul_le_mul_of_nonneg_left hvar
      (mul_nonneg (by norm_num) hD))

/-- The finite spectral converse, with a user-chosen accuracy parameter m and
use of any variance floor L strictly below the zero-field operator norm. -/
theorem ising_boolean_converse (J : Interaction V) (hc : MonotoneBoundaryCoupling J)
    (hL : Lebowitz J) (L : ℝ) (hL0 : 0 < L) (hNorm : L < matrixNorm (correlationMatrix J))
    (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) (m : ℕ) (hm : 0 < m) :
    ∃ f : State (∅ : Finset V) (fun _ ↦ false) → ℝ,
      (∀ s, f s = 1 ∨ f s = -1) ∧ 87/256 ≤ variance (zeroLaw J) f ∧
      1 - (1024/87) * (1 / (m : ℝ) + 144 * (m : ℝ)^2 * ((1-p)/p) / L) ≤
        jointClue (zeroLaw J) (bernoulliMask p hp.le h1) f := by
  obtain ⟨a, ha, ha2, hv⟩ := exists_nonnegative_direction J hc hL0.le hNorm
  let v := quad (correlationMatrix J) a
  obtain ⟨f, hf, hvar, hclue⟩ := boolean_from_direction J hL a ha ha2 v (hL0.trans hv) rfl
    p hp h1 m hm
  refine ⟨f, hf, hvar, le_trans ?_ hclue⟩
  apply sub_le_sub_left
  gcongr

end Ising
