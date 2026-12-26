import Gaussian.LogBudget
import Coarse.Uniform

namespace Journal.Gaussian
open Coarse Posterior Filter MeasureTheory
open scoped Topology

variable {d : ℕ}
set_option maxHeartbeats 700000

structure NearGain (σ γ t : ℝ) (p : NonSignalingPolicy d) : Prop where
  moments : FiniteActionMoments σ p
  bounded : ReceiverBound p (clipRadius σ t)
  improves : γ * (t * rareMassScale σ t) ≤
    (affineValue d σ t).toReal - (policyCost σ t p).toReal

/-- This reduction permits every subsequent estimate to use a strictly
positive, fixed lower bound on the normalized improvement. -/
theorem bounded_of_near {C : NonSignalingPolicy d → Prop} {σ u : ℝ} (hs : 1/2 < σ)
    (hu : 0 ≤ u) (h : ∀ k > u, ∀ γ > (0 : ℝ), ∀ᶠ t in cheapLimit,
      ∀ p : NonSignalingPolicy d, C p → NearGain σ γ t p →
        (affineValue d σ t).toReal - (policyCost σ t p).toReal ≤
          k * firstGainScale (gaussianScalarMaximum σ) σ t) :
    BoundedConverse C σ u := by
  intro k hk
  filter_upwards [h k hk _ (mul_pos (hu.trans_lt hk) (gaussianScalarMaximum_spec hs).1)] with t ht
  intro p hC hm hb _
  by_contra! ha
  apply ha.not_ge
  apply ht p hC
  exact ⟨hm,hb,by simpa only [firstGainScale,mul_assoc] using ha.le⟩

theorem near_coarse (d : ℕ) (σ γ : ℝ) (hγ : 0 < γ) :
    ∃ K > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d,
      NearGain σ γ t p → γ/2 * (t * rareMassScale σ t) + uniformCoarsePenalty σ t p ≤
        K * t * discardedProbability σ t p * observationScale t ^ 2 := by
  obtain ⟨C,hC,hc⟩ := policyCost_coarse_uniform d σ
  obtain ⟨K,hK,hk⟩ := log_budget_uniform σ C (γ/4) hC (by positivity)
  refine ⟨K,hK,?_⟩
  filter_upwards [hc (γ/4) (by positivity),hk] with t hc hk
  intro p hp
  have h := hc p hp.moments hp.bounded
  dsimp only at h
  linarith only [h,hk (discardedProbability σ t p) measureReal_nonneg,hp.improves]

structure CoarseBounds (σ K t : ℝ) (p : NonSignalingPolicy d) : Prop where
  rare : rareMassScale σ t ≤ K * discardedProbability σ t p * observationScale t ^ 2
  sender : let a := affineSlope σ t
           let h := observationScale t / 4
           keptSenderSquare σ a h p + discardedSenderSquare σ a h p ≤
             K * discardedProbability σ t p * observationScale t ^ 2
  tracking : let a := affineSlope σ t
             let h := observationScale t / 4
             keptTrackingSquare σ a (gain (a * σ)) h p + discardedTrackingSquare σ a h p ≤
               K * discardedProbability σ t p * t * observationScale t ^ 2

private theorem budget_split {P q t R γ K ε A B C : ℝ} (ht : 0 < t) (hγ : 0 < γ)
    (hK : 0 < K) (hP : 0 ≤ P) (hq : 0 ≤ q) (hε : ε ≤ 1/2)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h : γ/2 * (t * P) + (t/2 * A + (1-ε) * B + C) ≤ K * t * q * R^2) :
    let L := 2*K/γ + 2*K
    P ≤ L*q*R^2 ∧ A ≤ L*q*R^2 ∧ B+C ≤ L*q*t*R^2 := by
  have hb' := mul_le_mul_of_nonneg_right hε hb
  have ha' := mul_nonneg ht.le ha
  have hp' := mul_nonneg hγ.le (mul_nonneg ht.le hP)
  have hn : 0 ≤ 2*K*q*R^2 := by positivity
  have hn' : 0 ≤ 2*K/γ*q*R^2 := by positivity
  have hx : γ * (t * P) ≤ 2*K*q*R^2*t := by linarith only [h,hb,hb',ha',hc]
  have hx' : P ≤ 2*K/γ*q*R^2 := by
    apply (mul_le_mul_iff_right₀ ht).mp
    apply (mul_le_mul_iff_right₀ hγ).mp
    convert hx using 1
    field_simp
  dsimp only
  refine ⟨by linarith only [hx',hn],?_,?_⟩
  · apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [mul_nonneg ht.le hn',h,hb,hb',hc,hp']
  · linarith only [mul_nonneg ht.le hn',h,hb',hc,ha',hp']

theorem near_bounds (d : ℕ) (σ γ : ℝ) (hγ : 0 < γ) :
    ∃ K > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d,
      NearGain σ γ t p → CoarseBounds σ K t p := by
  obtain ⟨K,hK,hk⟩ := near_coarse d σ γ hγ
  have ht : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he := ht.rpow_const (p := (1/4 : ℝ)) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num : (1/4 : ℝ) ≠ 0)] at he
  refine ⟨2*K/γ + 2*K,by positivity,?_⟩
  have ht' : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ hp hl => ⟨hp,hl⟩⟩
  filter_upwards [hk,ht',(tendsto_order.mp he).2 (1/2) (by norm_num)] with t hk ht he
  intro p hp
  have hm : 0 < t * rareMassScale σ t := by
    simpa only [firstGainScale,one_mul] using firstGainScale_pos (σ := σ) zero_lt_one ht.1 ht.2
  have hP := (pos_of_mul_pos_right hm ht.1.le).le
  have h := hk p hp
  unfold uniformCoarsePenalty coarsePenalty at h
  obtain ⟨hr,hs,ht⟩ := budget_split ht.1 hγ hK hP measureReal_nonneg he.le
    (add_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _)))
    (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _)) h
  exact ⟨hr,hs,ht⟩

#print axioms bounded_of_near
#print axioms near_bounds
end Journal.Gaussian
