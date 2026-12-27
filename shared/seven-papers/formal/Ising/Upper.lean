import Ising.Operator
import Ising.Comparison

namespace Ising

open Finset
open scoped BigOperators

set_option maxHeartbeats 1300000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {B : Finset V} {η : Config V}

noncomputable def correlationMatrix (J : Interaction V) : Matrix V V ℝ := corr J

noncomputable def zeroLaw (J : Interaction V) := gibbs J 0 ∅ (fun _ ↦ false)

noncomputable def linearSpin (a : V → ℝ) (s : Config V) : ℝ := ∑ i, a i * spin (s i)

theorem corr_quad (J : Interaction V) (a : V → ℝ) :
    quad (correlationMatrix J) a = (zeroLaw J).mean (fun s ↦ (linearSpin a s.val)^2) := by
  unfold quad correlationMatrix corr pinnedMean zeroLaw Law.mean linearSpin
  simp only [pow_two]
  simp only [mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro s _
  ring

theorem corr_quad_nonneg (J : Interaction V) (a : V → ℝ) : 0 ≤ quad (correlationMatrix J) a := by
  rw [corr_quad]
  exact sum_nonneg fun s _ ↦ mul_nonneg ((zeroLaw J).nonneg s) (sq_nonneg _)

theorem average_osc (J : Interaction V) (hd : DSS J) (hc : MonotoneBoundaryCoupling J)
    (g : V → ℝ) (q : Law (Finset V)) (f : State B η → ℝ) (x : V) :
    osc (average (gibbs J g B η) q f) x ≤ reveal q x * ∑ y, corr J x y * osc f y := by
  let c := ∑ y, corr J x y * osc f y
  have hcn : 0 ≤ c := sum_nonneg fun y _ ↦ mul_nonneg (corr_nonneg J hc _ _) (osc_nonneg f _)
  apply osc_le _ x (mul_nonneg (reveal_nonneg q x) hcn)
  intro s t hst
  unfold average
  rw [← q.mean_sub]
  apply (q.abs_mean_le _).trans
  apply (q.mean_mono (fun U ↦ project_osc_pair J hd hc g U f hst)).trans
  change q.mean (fun U ↦ if x ∈ U then c else 0) ≤ reveal q x * c
  unfold reveal Law.mean
  rw [sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro U _
  by_cases h : x ∈ U <;> simp [h]

lemma osc_add_const (f : State B η → ℝ) (c : ℝ) (x : V) :
    osc (fun s ↦ f s + c) x = osc f x := by
  apply le_antisymm
  · apply osc_le _ _ (osc_nonneg _ _)
    intro s t h
    simpa only [add_sub_add_right_eq_sub] using diff_le_osc f h
  · apply osc_le _ _ (osc_nonneg _ _)
    intro s t h
    simpa only [add_sub_add_right_eq_sub] using diff_le_osc (fun s ↦ f s + c) h

theorem centeredEigen_le (J : Interaction V) (hd : DSS J) (hc : MonotoneBoundaryCoupling J)
    (g : V → ℝ) (q : Law (Finset V)) {r : ℝ}
    (v : EuclideanSpace ℝ (State B η)) (hv : v ≠ 0)
    (he : (centeredMatrix (gibbs J g B η) q).toEuclideanLin v = r • v) :
    r ≤ matrixNorm (weighted (correlationMatrix J) (reveal q)) := by
  by_cases hr : 0 < r
  · let μ := gibbs J g B η
    obtain ⟨f, hf⟩ := scale_surjective μ (gibbs_pos J g B η) (WithLp.ofLp v)
    have hEig s : average μ q f s - μ.mean f = r * f s := by
      have hh := congrArg (fun w : EuclideanSpace ℝ (State B η) ↦ WithLp.ofLp w s) he
      change (centeredMatrix μ q).mulVec (WithLp.ofLp v) s = r * WithLp.ofLp v s at hh
      rw [← hf, scale_mulVec, scale, mul_left_comm] at hh
      exact mul_left_cancel₀ (Real.sqrt_pos_of_pos (gibbs_pos J g B η s)).ne' hh
    have hnc : ∃ s t, f s ≠ f t := by
      by_contra! h
      let s₀ : State B η := ⟨η, fun _ _ ↦ rfl⟩
      have hfconst : f = fun _ ↦ f s₀ := funext fun s ↦ h s s₀
      have hzero s : f s = 0 := by
        have hh := hEig s
        rw [hfconst, average_const μ (gibbs_pos J g B η), μ.mean_const, sub_self] at hh
        have hc0 := (mul_eq_zero.mp hh.symm).resolve_left hr.ne'
        exact (h s s₀).trans hc0
      apply hv
      apply (WithLp.ofLp_eq_zero 2).mp
      rw [← hf]
      funext s
      change Real.sqrt (μ.mass s) * f s = 0
      rw [hzero, mul_zero]
    have heq : average μ q f = fun s ↦ r * f s + μ.mean f :=
      funext fun s ↦ by linarith only [hEig s]
    apply eigenvalue_le_weighted (correlationMatrix J) (reveal q) (osc f) hr
      (reveal_nonneg q) (osc_nonneg f) (osc_ne_zero_of_not_constant f hnc)
    intro x
    have hh := average_osc J hd hc g q f x
    change osc (average μ q f) x ≤ _ at hh
    rwa [heq, osc_add_const, osc_smul f x hr] at hh
  · exact (le_of_not_gt hr).trans (norm_nonneg _)

/-- Manuscript 2596 §1, for arbitrary real fields and fixed pins. The law on
subsets is independent of the spin configuration and may correlate memberships. -/
theorem ising_weighted_clue (J : Interaction V) (hd : DSS J) (hc : MonotoneBoundaryCoupling J)
    (g : V → ℝ) (q : Law (Finset V)) (f : State B η → ℝ) :
    jointClue (gibbs J g B η) q f ≤
      min 1 (matrixNorm (weighted (correlationMatrix J) (reveal q))) := by
  let μ := gibbs J g B η
  have hp := gibbs_pos J g B η
  apply le_min (jointClue_le_one μ hp q f)
  let c := matrixNorm (weighted (correlationMatrix J) (reveal q))
  have hb := quad_le_of_eigen (centeredMatrix μ q) (centeredMatrix_symm μ q)
    (scale μ (center μ f)) (c := c)
    (fun _ v hv he ↦ centeredEigen_le J hd hc g q v hv he)
  simp only [centeredMatrix_quad, center_mean, sub_zero, scale_sum_sq] at hb
  change μ.mean (fun s ↦ center μ f s * average μ q (center μ f) s) ≤ c * variance μ f at hb
  rw [jointClue_eq μ hp]
  rcases (variance_nonneg μ f).eq_or_lt with hz | hpos
  · rw [← hz, div_zero]
    exact norm_nonneg _
  · apply (div_le_iff₀ hpos).mpr
    exact hb

theorem ising_delta_clue (J : Interaction V) (hd : DSS J) (hc : MonotoneBoundaryCoupling J)
    (g : V → ℝ) (q : Law (Finset V)) (f : State B η → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hmax : ∀ x, reveal q x ≤ δ) :
    jointClue (gibbs J g B η) q f ≤ min 1 (δ * matrixNorm (correlationMatrix J)) :=
  (ising_weighted_clue J hd hc g q f).trans (min_le_min_left 1
    (weighted_norm_le _ _ (corr_symm J) (corr_quad_nonneg J) (reveal_nonneg q) hδ hmax))

end Ising
