import Ising.Projection
import Ising.PlanarBulk

namespace Ising

open Finset
open scoped BigOperators
set_option maxHeartbeats 1600000

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem spinMarginal_pos {W : Type*} [Fintype W] [DecidableEq W]
    (μ : Law (ZeroState V)) (hμ : ∀ s, 0 < μ.mass s) (e : W ↪ V) (s : ZeroState W) :
    0 < (spinMarginal μ e).mass s := by
  let x : ZeroState V := ⟨Function.extend e s.val (fun _ ↦ false),
    fun _ h ↦ False.elim (notMem_empty _ h)⟩
  have hx : restrictSpin e x = s := by
    apply Subtype.ext
    funext i
    exact e.injective.extend_apply s.val (fun _ ↦ false) i
  have h := μ.fiberMass_pos (restrictSpin e) (hμ x)
  rw [hx] at h
  exact h

noncomputable def tiePlusMajority (s : ZeroState V) : ℝ := threshold 0 (magnetization s)

theorem tiePlusMajority_boolean (s : ZeroState V) :
    tiePlusMajority s = 1 ∨ tiePlusMajority s = -1 := threshold_boolean _ _

theorem majority_times_total (s : ZeroState V) :
    tiePlusMajority s * magnetization s = |magnetization s| := by
  by_cases h : 0 ≤ magnetization s
  · simp [tiePlusMajority, threshold, h, abs_of_nonneg h]
  · simp [tiePlusMajority, threshold, h, abs_of_neg (lt_of_not_ge h)]

lemma thin_total_mean (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) (s : ZeroState V) :
    (bernoulliMask p hp.le h1).mean (fun U ↦ thinEstimate p (fun _ ↦ 1) U s.val) =
      magnetization s := by
  unfold thinEstimate magnetization
  rw [Law.mean_sum]
  apply sum_congr rfl
  intro i _
  have h := bernoulli_site_mean p hp.le h1 i (fun b ↦ if b then p⁻¹ * spin (s.val i) else 0)
  simpa [← mul_assoc, hp.ne'] using h

lemma majority_linear_loss (μ : Law (ZeroState V)) (hmean : μ.mean magnetization = 0)
    (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) (t : ℝ) :
    let F := tiePlusMajority (V := V)
    let S := magnetization (V := V)
    let q : Law (Finset V) := bernoulliMask p hp.le h1
    let P := fun U (s : ZeroState V) ↦ μ.mean F + t * thinEstimate p (fun _ ↦ 1) U s.val
    q.mean (fun U ↦ μ.mean (fun s ↦ (F s - P U s)^2)) =
      variance μ F - (2*t)*μ.mean (fun s ↦ |S s|) +
        t^2*(μ.mean (fun s ↦ (S s)^2) + ((1-p)/p)*Fintype.card V) := by
  let F := tiePlusMajority (V := V)
  let S := magnetization (V := V)
  let q : Law (Finset V) := bernoulliMask p hp.le h1
  let H := fun U (s : ZeroState V) ↦ thinEstimate p (fun _ ↦ 1) U s.val
  let m := μ.mean F
  let e := ((1-p)/p)*(Fintype.card V : ℝ)
  have hm s : q.mean (fun U ↦ H U s) = S s := thin_total_mean p hp h1 s
  have herr s : q.mean (fun U ↦ (H U s - S s)^2) = e := by
    simpa [q, H, S, magnetization, e, nsmul_eq_mul] using
      bernoulli_mse p hp h1 (fun _ : V ↦ 1) s.val
  have hpoint (s : ZeroState V) :
      q.mean (fun U ↦ (F s - (m + t * H U s))^2) =
        (F s-m)^2 - (2*t)*|S s| + (2*t*m)*S s + t^2*((S s)^2+e) := by
    have he U : (F s - (m + t * H U s))^2 =
        (F s-m)^2 - (2*t)*(F s * S s) + (2*t*m)*S s + t^2*((S s)^2+(H U s-S s)^2) -
          (2*t*(F s-m-t*S s))*(H U s-S s) := by ring
    simp only [he, q.mean_sub, q.mean_add, q.mean_smul, q.mean_const, herr, hm, sub_self,
      mul_zero, sub_zero]
    rw [show F s * S s = |S s| from majority_times_total s]
  dsimp only
  rw [Law.mean_swap]
  change μ.mean (fun s ↦ q.mean (fun U ↦ (F s - (m + t * H U s))^2)) = _
  simp only [hpoint, μ.mean_add, μ.mean_sub, μ.mean_smul, μ.mean_const,
    show μ.mean S = 0 from hmean, mul_zero, add_zero]
  rfl

/-- A direct quantitative alternative to the asymptotic majority criterion.
Only an absolute first moment and a bound on the sampling noise are needed. -/
theorem majority_bernoulli_clue (μ : Law (ZeroState V)) (hμ : ∀ s, 0 < μ.mass s)
    (hmean : μ.mean magnetization = 0) (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1)
    (hv : 0 < variance μ tiePlusMajority)
    {v : ℝ} (hpos : 0 < v) (he : μ.mean (fun s ↦ (magnetization s)^2) = v)
    (htail : 3/16 ≤ μ.prob (fun s ↦ Real.sqrt v/2 ≤ |magnetization s|))
    (hnoise : ((1-p)/p)*Fintype.card V ≤ v) :
    9/2048 ≤ jointClue μ (bernoulliMask p hp.le h1) tiePlusMajority := by
  classical
  let F := tiePlusMajority (V := V)
  let S := magnetization (V := V)
  let t := 3/(64*Real.sqrt v)
  let P := fun U (s : ZeroState V) ↦ μ.mean F + t * thinEstimate p (fun _ ↦ 1) U s.val
  have hobs U (s s' : ZeroState V) (h : observe U s = observe U s') : P U s = P U s' := by
    unfold P thinEstimate
    congr 2
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ U
    · simp [hi, (observe_eq_iff U s s').mp h i hi]
    · simp [hi]
  have hvar : variance μ F ≤ 1 := by
    have hs (s : ZeroState V) : (F s)^2 = 1 := by
      rcases tiePlusMajority_boolean s with h | h <;> norm_num [F, h]
    rw [variance_expand]
    simp only [hs, μ.mean_const]
    exact sub_le_self _ (sq_nonneg _)
  have hroot := Real.sqrt_pos_of_pos hpos
  have habs : (Real.sqrt v/2)*(3/16) ≤ μ.mean (fun s ↦ |S s|) := by
    apply (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ Real.sqrt v/2)).trans
    unfold Law.prob
    rw [← μ.mean_smul]
    apply μ.mean_mono
    intro s
    split
    · rename_i h
      rw [mul_one]
      exact h
    · rw [mul_zero]
      exact abs_nonneg _
  have h := prediction_lower μ hμ (bernoulliMask p hp.le h1) F P hobs hv
  have hL := majority_linear_loss μ hmean p hp h1 t
  dsimp only at hL
  unfold P F at h
  rw [hL, he] at h
  apply le_trans _ h
  rw [le_sub_comm, div_le_iff₀ hv]
  have ht : 0 < t := by unfold t; positivity
  have hgain : (2*t)*((Real.sqrt v/2)*(3/16)) - t^2*(v+v) = 9/2048 := by
    unfold t
    field_simp
    nlinarith only [Real.sq_sqrt hpos.le]
  have h₁ := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 2*t)
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add_right hnoise v) (sq_nonneg t)
  unfold S at h₁
  unfold F at hvar
  linarith only [hgain, h₁, h₂, hvar]

end Ising
