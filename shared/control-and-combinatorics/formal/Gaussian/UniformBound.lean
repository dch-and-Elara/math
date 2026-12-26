import Gaussian.CodeGain
import Gaussian.ClipLimit
import Clipping.Strategies

namespace Journal.Gaussian
open MeasureTheory Filter Set
open scoped ENNReal Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {d : ℕ}

noncomputable def clipRadius (σ t : ℝ) := clipMultiple σ * observationScale t
noncomputable def tailLoss (d : ℕ) (σ t : ℝ) :=
  (4 * noiseTailSecondMoment (d := d) (clipRadius σ t)).toReal

theorem clipRadius_nonneg (σ t : ℝ) : 0 ≤ clipRadius σ t :=
  mul_nonneg (clipMultiple_pos σ).le (Real.sqrt_nonneg _)

theorem noiseTail_le_integral (d : ℕ) (B : ℝ) :
    (noiseTailSecondMoment (d := d) B).toReal ≤
      ∫ n in {n : Signal d | B ≤ ‖n‖}, ‖n‖^2 ∂sourceLaw d 1 := by
  let S := {n : Signal d | B ≤ ‖n‖}
  have hs : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hi := (source_square_integrable d 1).restrict (s := S)
  have h : noiseTailSecondMoment (d := d) B ≤
      ENNReal.ofReal (∫ n in S, ‖n‖^2 ∂sourceLaw d 1) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
      ← lintegral_indicator hs]
    apply lintegral_mono
    intro n
    dsimp only
    split_ifs with hn
    · rw [indicator_of_mem (show n ∈ S from hn.le)]
    · exact bot_le
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at h'
  exact h'

theorem tailLoss_limit {σ : ℝ} (hs : 1/2 < σ) (d : ℕ) :
    Tendsto (fun t => tailLoss d σ t / firstGainScale (gaussianScalarMaximum σ) σ t)
      cheapLimit (𝓝 0) := by
  have hψ := (gaussianScalarMaximum_spec hs).1
  have h := (clip_noise_negligible d σ).div_const (gaussianScalarMaximum σ)
  rw [zero_div] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [firstGainScale_eventually_pos (σ := σ) hψ] with t ht
    exact div_nonneg ENNReal.toReal_nonneg ht.le
  · filter_upwards [firstGainScale_eventually_pos (σ := σ) hψ] with t ht
    rw [← div_mul_eq_div_div]
    rw [show t * rareMassScale σ t * gaussianScalarMaximum σ =
      firstGainScale (gaussianScalarMaximum σ) σ t by unfold firstGainScale; ring]
    apply div_le_div_of_nonneg_right _ ht.le
    unfold tailLoss
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    exact mul_le_mul_of_nonneg_left (noiseTail_le_integral d (clipRadius σ t)) (by norm_num)

def ReceiverBound (p : NonSignalingPolicy d) (B : ℝ) :=
  ∀ x y, ∀ᵐ uv ∂p.joint (x,y), ‖uv.2 - y‖ ≤ B

def classicalFamily (p : NonSignalingPolicy d) : Prop :=
  ∃ q : DeterministicPolicy d, q.toNonSignaling = p

def quantumFamily (p : NonSignalingPolicy d) : Prop :=
  ∃ n, ∃ q : FiniteQuantumPolicy d n, q.toNonSignaling = p

/-- Only bounded receiver offsets and policies that improve the affine
benchmark need to be considered. The bound must hold uniformly in the policy. -/
def BoundedConverse (C : NonSignalingPolicy d → Prop) (σ u : ℝ) : Prop :=
  ∀ k > u, ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, C p → FiniteActionMoments σ p →
    ReceiverBound p (clipRadius σ t) → (policyCost σ t p).toReal < (affineValue d σ t).toReal →
      (affineValue d σ t).toReal - (policyCost σ t p).toReal ≤
        k * firstGainScale (gaussianScalarMaximum σ) σ t

theorem gainUpper_of_bounded {C : NonSignalingPolicy d → Prop} {σ u : ℝ} (hs : 1/2 < σ)
    (hu : 0 ≤ u) (hC : ∀ p, C p → ∀ B, C (p.clipReceiver B))
    (V : ℝ → ℝ≥0∞) (hV : ∀ t, V t ≠ ⊤)
    (hl : ∀ t a, (∀ p, C p → FiniteActionMoments σ p → a ≤ policyCost σ t p) → a ≤ V t)
    (h : BoundedConverse C σ u) :
    GainUpper cheapLimit (relativeGain d σ V) u := by
  intro k hk
  obtain ⟨b,hb,hk'⟩ := exists_between hk
  have hpos := (gaussianScalarMaximum_spec hs).1
  filter_upwards [h b hb,(tendsto_order.mp (tailLoss_limit hs d)).2 _ (sub_pos.mpr hk'),
    firstGainScale_eventually_pos (σ := σ) hpos] with t ht he hscale
  let s := firstGainScale (gaussianScalarMaximum σ) σ t
  let A := (affineValue d σ t).toReal
  have ho : A - b*s - tailLoss d σ t ≤ (V t).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal (hV t)).mp
    apply hl
    intro p hp hm
    have hr := clipRadius_nonneg σ t
    let q := p.clipReceiver (clipRadius σ t)
    have hq : A - (policyCost σ t q).toReal ≤ b*s := by
      by_cases hx : (policyCost σ t q).toReal < A
      · exact ht q (hC p hp _) (finiteActionMoments_clipReceiver σ p hr hm)
          (p.clipReceiver_joint_ae_bound hr) hx
      · exact (sub_nonpos.mpr (le_of_not_gt hx)).trans (mul_nonneg (hu.trans hb.le) hscale.le)
    have hcost := policyCost_clipReceiver_le σ t p hr
    have hpfin : policyCost σ t p ≠ ⊤ := (policyCost_finite_of_moments hm).ne
    have hfin : 4 * noiseTailSecondMoment (d := d) (clipRadius σ t) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (noiseTailSecondMoment_lt_top _ _).ne
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hpfin,hfin⟩) hcost
    rw [ENNReal.toReal_add hpfin hfin] at hreal
    apply ENNReal.ofReal_le_of_le_toReal
    change (policyCost σ t q).toReal ≤ (policyCost σ t p).toReal + tailLoss d σ t at hreal
    linarith only [hq,hreal]
  have htail : tailLoss d σ t < (k-b)*s := (div_lt_iff₀ hscale).mp he
  change (A - (V t).toReal) / s < k
  apply (div_lt_iff₀ hscale).mpr
  linarith only [htail,ho]

theorem classicalUpper_of_bounded {σ : ℝ} (hs : 1/2 < σ)
    (h : BoundedConverse (classicalFamily (d := d)) σ
      (sphericalCodeNumber d (signalRadius σ) : ℝ)) : ClassicalFirstGainTarget d σ := by
  apply (classicalFirstGain_iff_upper d hs).mpr
  refine gainUpper_of_bounded hs (by positivity) ?_ _ (fun t => (deterministicValue_lt_top d σ t).ne)
    ?_ h
  · rintro _ ⟨q,rfl⟩ B
    exact ⟨q.clipReceiver B, q.clipReceiver_toNonSignaling B⟩
  · intro t a h
    exact le_iInf fun p => h _ ⟨p.1,rfl⟩ p.2

theorem quantumUpper_of_bounded {σ u : ℝ} (hs : 1/2 < σ) (hu : 0 ≤ u)
    (h : BoundedConverse (quantumFamily (d := d)) σ u) :
    GainUpper cheapLimit (relativeGain d σ (quantumValue d σ)) u := by
  refine gainUpper_of_bounded hs hu ?_ _ (fun t => (quantumValue_lt_top d σ t).ne) ?_ h
  · rintro _ ⟨n,q,rfl⟩ B
    exact ⟨n,q.clipReceiver B, q.clipReceiver_toNonSignaling B⟩
  · intro t a h
    exact le_iInf fun n => le_iInf fun p => h _ ⟨n,p.1,rfl⟩ p.2

#print axioms tailLoss_limit
#print axioms classicalUpper_of_bounded
#print axioms quantumUpper_of_bounded
end Journal.Gaussian
