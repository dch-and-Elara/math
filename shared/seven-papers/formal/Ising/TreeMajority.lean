import Ising.TreeSphere
import Ising.MajorityEstimate

namespace Ising

open Finset Filter
open scoped BigOperators Topology
set_option maxHeartbeats 1800000

lemma tiePlusMajority_mean {V : Type*} [Fintype V] [DecidableEq V] (μ : Law (ZeroState V)) :
    μ.mean tiePlusMajority = 2 * μ.prob (fun s ↦ 0 ≤ magnetization s) - 1 := by
  classical
  have h : tiePlusMajority (V := V) = fun s ↦ 2 * (if 0 ≤ magnetization s then 1 else 0) - 1 := by
    funext s
    by_cases hs : 0 ≤ magnetization s <;> norm_num [tiePlusMajority, threshold, hs]
  rw [h, μ.mean_sub, μ.mean_smul, μ.mean_const]
  rfl

private lemma sphereCard_positive (b r : ℕ) (hb : 1 < b) :
    0 < (Fintype.card (SphereSites b r) : ℝ) := by
  rw [Fintype.card_prod, Fintype.card_fin, card_leaves, Nat.cast_mul, Nat.cast_pow]
  exact mul_pos (by positivity) (pow_pos (by exact_mod_cast (show 0 < b by omega)) _)

theorem sphere_majority_hypotheses (b : ℕ) (hb : 1 < b) (β : ℝ) (hβ : 0 ≤ β)
    (hθ : (b:ℝ)*(Real.tanh β)^2 = 1) (hK : BallTwoPoint b β hβ)
    (hL : ∀ r, Lebowitz (ballInteraction b r β hβ)) :
    let μ := fun r ↦ sphereLaw b r β hβ
    let a := fun r ↦ Real.sqrt ((μ r).mean (fun s ↦ (magnetization s)^2))/2
    (∀ r, 0 < a r) ∧
    Tendsto (fun r ↦ a r / Real.sqrt (Fintype.card (SphereSites b r):ℝ)) atTop atTop ∧
    (∀ r, 3/16 ≤ (μ r).prob (fun s ↦ a r ≤ |magnetization s|)) ∧
    (∀ r, |(μ r).mean tiePlusMajority| ≤ 13/16) ∧
    (∀ r, 87/256 ≤ variance (μ r) tiePlusMajority) := by
  dsimp only
  let μ := fun r ↦ sphereLaw b r β hβ
  let v := fun r ↦ (μ r).mean (fun s ↦ (magnetization s)^2)
  let N := fun r ↦ (Fintype.card (SphereSites b r) : ℝ)
  let a := fun r ↦ Real.sqrt (v r)/2
  let c := (((b-1:ℕ):ℝ)*(Real.tanh β)^2)
  have hθpos : 0 < (Real.tanh β)^2 := by
    rcases (sq_nonneg (Real.tanh β)).eq_or_lt with h | h
    · rw [← h, mul_zero] at hθ
      norm_num at hθ
    · exact h
  have hc : 0 < c := mul_pos (by exact_mod_cast (show 0 < b-1 by omega)) hθpos
  have hv r : 0 < v r := (mul_pos (sphereCard_positive b r hb) (by positivity : 0 < 1+(r:ℝ)*c)).trans_le
    (sphere_moment₂_critical b r hb β hβ hθ hK)
  have ha r : 0 < a r := div_pos (Real.sqrt_pos_of_pos (hv r)) (by norm_num)
  have hR (r : ℕ) : 1+(r:ℝ)*c ≤ v r / N r :=
    (le_div_iff₀ (sphereCard_positive b r hb)).mpr (by
      simpa only [mul_comm] using sphere_moment₂_critical b r hb β hβ hθ hK)
  have ht : Tendsto (fun r ↦ v r / N r) atTop atTop := by
    apply tendsto_atTop_mono (fun (r : ℕ) ↦ (le_add_of_nonneg_left zero_le_one).trans (hR r))
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hc
  have hta : Tendsto (fun r ↦ a r / Real.sqrt (N r)) atTop atTop := by
    have he r : a r / Real.sqrt (N r) = Real.sqrt (v r / N r) * (1/2) := by
      unfold a
      rw [Real.sqrt_div (hv r).le]
      ring
    exact (Real.tendsto_sqrt_atTop.comp ht |>.atTop_mul_const (by norm_num : (0:ℝ)<1/2)).congr
      (fun r ↦ (he r).symm)
  have htail r : 3/16 ≤ (μ r).prob (fun s ↦ a r ≤ |magnetization s|) :=
    (μ r).paley_quarter magnetization (hv r) rfl (sphere_moment₄ b r β hβ (hL (r+1)))
  have hp r : 3/32 ≤ (μ r).prob (fun s ↦ 0 ≤ magnetization s) ∧
      3/32 ≤ 1 - (μ r).prob (fun s ↦ 0 ≤ magnetization s) := by
    have hs := sphere_tail_symm b r β hβ (a r)
    have he : (fun s : ZeroState (SphereSites b r) ↦ a r ≤ |magnetization s|) =
        fun s ↦ a r ≤ magnetization s ∨ magnetization s ≤ -a r := by
      funext s
      exact propext (le_abs.trans (or_congr Iff.rfl ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩))
    have ht' := htail r
    rw [he, (μ r).prob_or_disjoint _ _ (fun s h₁ h₂ ↦ by linarith [ha r])] at ht'
    change (μ r).prob _ = _ at hs
    have hplus : 3/32 ≤ (μ r).prob (fun s ↦ a r ≤ magnetization s) := by linarith only [ht', hs]
    have hminus : 3/32 ≤ (μ r).prob (fun s ↦ magnetization s ≤ -a r) := by linarith only [ht', hs]
    constructor
    · exact hplus.trans ((μ r).prob_mono fun s h ↦ (ha r).le.trans h)
    · rw [← (μ r).prob_compl]
      exact hminus.trans ((μ r).prob_mono fun s h hh ↦ by linarith [ha r])
  refine ⟨ha, hta, htail, ?_, ?_⟩
  · intro r
    rw [tiePlusMajority_mean, abs_le]
    exact ⟨by linarith [(hp r).1], by linarith [(hp r).2]⟩
  · intro r
    unfold tiePlusMajority
    rw [threshold_variance]
    have hh := mul_nonneg (sub_nonneg.mpr (hp r).1) (sub_nonneg.mpr (hp r).2)
    nlinarith only [hh]

/-- The sphere of radius r+1 has a directly specified thinning probability. -/
noncomputable def sphereRate (b : ℕ) (β : ℝ) (r : ℕ) : ℝ :=
  (1 + (r:ℝ)*(((b-1:ℕ):ℝ)*(Real.tanh β)^2))⁻¹

lemma sphereRate_pos (b : ℕ) (β : ℝ) (r : ℕ) : 0 < sphereRate b β r := by
  unfold sphereRate
  positivity

lemma sphereRate_le_one (b : ℕ) (β : ℝ) (r : ℕ) : sphereRate b β r ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

lemma sphereRate_tendsto_zero (b : ℕ) (hb : 1 < b) (β : ℝ)
    (hθ : (b:ℝ)*(Real.tanh β)^2 = 1) :
    Tendsto (sphereRate b β) atTop (𝓝 0) := by
  let c := (((b-1:ℕ):ℝ)*(Real.tanh β)^2)
  have hθpos : 0 < (Real.tanh β)^2 := by
    by_contra! h
    have hz := le_antisymm h (sq_nonneg _)
    rw [hz, mul_zero] at hθ
    norm_num at hθ
  have hc : 0 < c := mul_pos (by exact_mod_cast (show 0 < b-1 by omega)) hθpos
  have ht : Tendsto (fun r : ℕ ↦ 1+(r:ℝ)*c) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hc)
  exact tendsto_inv_atTop_zero.comp ht

noncomputable def sphereSample (b : ℕ) (β : ℝ) (r : ℕ) : Law (Finset (SphereSites b r)) :=
  bernoulliMask (sphereRate b β r) (sphereRate_pos b β r).le (sphereRate_le_one b β r)

theorem sphere_majority_reconstruction (b : ℕ) (hb : 1 < b)
    (β : ℝ) (hβ : 0 ≤ β) (hθ : (b:ℝ)*(Real.tanh β)^2 = 1)
    (hK : BallTwoPoint b β hβ) (hL : ∀ r, Lebowitz (ballInteraction b r β hβ)) (r : ℕ) :
    9/2048 ≤ jointClue (sphereLaw b r β hβ) (sphereSample b β r) tiePlusMajority ∧
    87/256 ≤ variance (sphereLaw b r β hβ) tiePlusMajority := by
  obtain ⟨_, _, ht, _, hv⟩ := sphere_majority_hypotheses b hb β hβ hθ hK hL
  refine ⟨?_, hv r⟩
  let c := (((b-1:ℕ):ℝ)*(Real.tanh β)^2)
  let N := (Fintype.card (SphereSites b r):ℝ)
  have hN : 0 < N := sphereCard_positive b r hb
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 < 1+(r:ℝ)*c := by positivity
  have hlow := sphere_moment₂_critical b r hb β hβ hθ hK
  apply majority_bernoulli_clue _ (spinMarginal_pos _ (gibbs_pos _ _ _ _) _)
    (sphere_mean b r β hβ) _ (sphereRate_pos b β r) (sphereRate_le_one b β r)
    ((by norm_num : (0:ℝ) < 87/256).trans_le (hv r)) ((mul_pos hN hd).trans_le hlow) rfl (ht r)
  apply le_trans _ hlow
  change (1-(1+(r:ℝ)*c)⁻¹)/(1+(r:ℝ)*c)⁻¹ * N ≤ N*(1+(r:ℝ)*c)
  rw [div_inv_eq_mul, sub_mul, inv_mul_cancel₀ hd.ne']
  nlinarith only [hN]

theorem ball_leaf_majority_reconstruction (b : ℕ) (hb : 1 < b)
    (β : ℝ) (hβ : 0 ≤ β) (hθ : (b:ℝ)*(Real.tanh β)^2 = 1)
    (hK : BallTwoPoint b β hβ) (hL : ∀ r, Lebowitz (ballInteraction b r β hβ)) :
    Tendsto (sphereRate b β) atTop (𝓝 0) ∧ ∀ r,
      let q := promoteMask (sphereSample b β r) (sphereEmbedding b r)
      let f := tiePlusMajority ∘ restrictSpin (sphereEmbedding b r)
      let μ := zeroLaw (ballInteraction b (r+1) β hβ)
      (∀ x, reveal q x ≤ sphereRate b β r) ∧ (∀ s, f s = 1 ∨ f s = -1) ∧
        9/2048 ≤ jointClue μ q f ∧ 87/256 ≤ variance μ f := by
  refine ⟨sphereRate_tendsto_zero b hb β hθ, fun r ↦ ?_⟩
  dsimp only
  refine ⟨reveal_promoteMask_le _ _ (sphereRate_pos b β r).le
    (fun i ↦ (bernoulli_reveal _ _ _ i).le), fun s ↦ tiePlusMajority_boolean _, ?_⟩
  rw [← jointClue_marginal, ← variance_marginal]
  exact sphere_majority_reconstruction b hb β hβ hθ hK hL r

/-- The same majority and leaf experiment in the infinite free broadcast. -/
theorem freeBroadcast_leaf_majority_reconstruction (b : ℕ) (hb : 1 < b)
    (β : ℝ) (hβ : 0 ≤ β) (hθ : (b:ℝ)*(Real.tanh β)^2 = 1)
    (hGibbs : FiniteBroadcastGibbs b β hβ) (hK : BallTwoPoint b β hβ)
    (hL : ∀ r, Lebowitz (ballInteraction b r β hβ)) (r : ℕ) :
    let μ := treeCylinder (freeBroadcastMeasure b β)
      ((sphereEmbedding b r).trans (treeBallEmbedding b (r+1)))
    9/2048 ≤ jointClue μ (sphereSample b β r) tiePlusMajority ∧
    87/256 ≤ variance μ tiePlusMajority := by
  dsimp only
  rw [treeCylinder_restrict, freeBroadcast_ball_gibbs b _ β hβ hGibbs]
  exact sphere_majority_reconstruction b hb β hβ hθ hK hL r

end Ising
