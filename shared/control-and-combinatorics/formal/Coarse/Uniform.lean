import Coarse.Estimate
import Gaussian.UniformComparison

namespace Journal.Coarse

open Journal.Gaussian Journal.Gaussian.Threshold Journal.ComparisonBound Journal.Posterior Filter MeasureTheory
open scoped Topology

/-- Both numerical cap conditions hold at the paper's observation and
clipping scales with a fixed linear coefficient. -/
theorem coarse_cap_conditions_eventually (d : ℕ) (σ : ℝ) :
    ∃ L ≥ (0 : ℝ), ∀ᶠ t in cheapLimit,
      capLinear d (clipRadius σ t) * affineSlope σ t ≤ L * t * (observationScale t / 4) ∧
      capConstant d (clipRadius σ t) (gain (affineSlope σ t * σ)) ≤ t / 8 * (observationScale t / 4) ^ 2 := by
  let K := 4 * clipMultiple σ + 1
  let L := 2 * slopeBound σ * K * (1 + noiseSquare d)
  let M := 16 * (slopeBound σ ^ 2 * σ ^ 2) * K * (1 + 2 * noiseSquare d)
  have hA : 0 ≤ slopeBound σ := by unfold slopeBound; positivity
  have hK : 0 ≤ K := by unfold K; have := (clipMultiple_pos σ).le; positivity
  have hN : 0 ≤ noiseSquare d := noiseSquare_nonneg d
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨L, by unfold L; positivity, ?_⟩
  have ht' : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 / (1 + M) :=
    eventually_cheapLimit_iff.mpr ⟨_, by positivity, fun _ hp hl => ⟨hp,hl⟩⟩
  filter_upwards [ht', observationScale_tendsto.eventually (eventually_ge_atTop (4 : ℝ))] with t ht hR
  have hh : 1 ≤ observationScale t / 4 := by linarith
  have hB : clipRadius σ t + 1 ≤ K * (observationScale t / 4) := by
    unfold clipRadius K
    linarith only [hh]
  have hsmall : M * t ≤ observationScale t / 4 := by
    have hx := (lt_div_iff₀ (by positivity : 0 < 1 + M)).mp ht.2
    linarith only [ht.1, hh, hx]
  exact cap_coefficients_of_scale σ t (observationScale t / 4) (clipRadius σ t) K ht.1
    (zero_le_one.trans hh) (clipRadius_nonneg σ t) hB hsmall

/-- The part of the cost retained in the coarse estimate, at the scales
used by the uniform converse. -/
noncomputable def uniformCoarsePenalty {d : ℕ} (σ t : ℝ) (p : NonSignalingPolicy d) : ℝ :=
  coarsePenalty σ t (affineSlope σ t) (gain (affineSlope σ t * σ))
    (observationScale t / 4) (t ^ (1/4 : ℝ)) p

noncomputable def discardedProbability {d : ℕ} (σ t : ℝ) (p : NonSignalingPolicy d) : ℝ :=
  (actualLaw σ p).real (discarded d (affineSlope σ t) (observationScale t / 4))

theorem policyCost_coarse_uniform_tail (d : ℕ) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d,
      FiniteActionMoments σ p → ReceiverBound p (clipRadius σ t) →
      let q := discardedProbability σ t p
      (affineValue d σ t).toReal - (policyCost σ t p).toReal + uniformCoarsePenalty σ t p ≤
        C * t * (q * Real.log (Real.exp 1 / q)) +
          sourceTailCost d σ t (affineSlope σ t) (gain (affineSlope σ t * σ))
            (observationScale t / 4) (t ^ (1/4 : ℝ)) := by
  obtain ⟨L,hL,hcap⟩ := coarse_cap_conditions_eventually d σ
  obtain ⟨C,hC,hcoarse⟩ := policyCost_coarse_log d σ L hL
  refine ⟨C,hC,?_⟩
  have ht' : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ hp hl => ⟨hp,hl⟩⟩
  filter_upwards [ht', hcap] with t ht h
  intro p hm hb
  exact hcoarse t (observationScale t / 4) (t ^ (1/4 : ℝ)) (clipRadius σ t) p ht.1 ht.2.le
    (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (Real.rpow_pos_of_pos ht.1 _)
    (Real.rpow_le_one ht.1.le ht.2.le (by norm_num)) (clipRadius_nonneg σ t) hm (hb.static σ) h.1 h.2

/-- Uniform coarse estimate with the source-tail contribution absorbed into
any prescribed fraction of the first-gain scale. -/
theorem policyCost_coarse_uniform (d : ℕ) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d,
      FiniteActionMoments σ p → ReceiverBound p (clipRadius σ t) →
      let q := discardedProbability σ t p
      (affineValue d σ t).toReal - (policyCost σ t p).toReal + uniformCoarsePenalty σ t p ≤
        C * t * (q * Real.log (Real.exp 1 / q)) + δ * (t * rareMassScale σ t) := by
  obtain ⟨C,hC,hcoarse⟩ := policyCost_coarse_uniform_tail d σ
  refine ⟨C,hC,fun δ hδ => ?_⟩
  have ht' : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ hp hl => ⟨hp,hl⟩⟩
  filter_upwards [ht', hcoarse, (tendsto_order.mp (SourceDecay.sourceTailCost_tendsto d σ)).2 δ hδ]
    with t ht hc htail
  intro p hm hb
  have hs : 0 < t * rareMassScale σ t := by
    simpa only [firstGainScale, one_mul] using firstGainScale_pos (σ := σ) zero_lt_one ht.1 ht.2
  exact (hc p hm hb).trans (add_le_add le_rfl ((div_lt_iff₀ hs).mp htail).le)

#print axioms coarse_cap_conditions_eventually
#print axioms policyCost_coarse_uniform_tail
#print axioms policyCost_coarse_uniform

end Journal.Coarse
