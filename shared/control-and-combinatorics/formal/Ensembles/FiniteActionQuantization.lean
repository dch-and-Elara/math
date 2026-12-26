import Ensembles.ActionTruncation
import Mathlib.MeasureTheory.Function.SimpleFuncDense

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-- Pointwise continuity of the physical payoff, including the channel density. -/
theorem continuous_physicalPayoff {d : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun s : Transcript d => physicalPayoff t s.1 s.2) := by
  let F (s : Transcript d) :=
    (Real.exp (-(‖s.1.2 - s.2.1‖ ^ 2) / 2) / Real.sqrt (2 * Real.pi) ^ d) *
      (t * ‖s.2.1 - s.1.1‖ ^ 2 + ‖s.2.1 - s.2.2‖ ^ 2)
  have hm : Continuous F := by dsimp [F]; fun_prop
  have heq (s : Transcript d) : physicalPayoff t s.1 s.2 = ENNReal.ofReal (F s) := by
    unfold physicalPayoff noiseLikelihood stageLoss
    rw [← ENNReal.ofReal_mul ht,
      ← ENNReal.ofReal_add (mul_nonneg ht (sq_nonneg _)) (sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.continuous_ofReal.comp hm).congr (fun s => (heq s).symm)

/-- A finite-range quantizer which stays within the radius cutoff everywhere. -/
noncomputable def ballQuantizer (d : ℕ) (R : ℝ) (hR : 0 ≤ R) (k : ℕ) :
    SimpleFunc (Signal d) (Signal d) :=
  SimpleFunc.approxOn id measurable_id (Metric.closedBall 0 R) 0
    (by simpa [Metric.mem_closedBall] using hR) k

theorem ballQuantizer_bound (d : ℕ) (R : ℝ) (hR : 0 ≤ R) (k : ℕ) (v : Signal d) :
    ‖ballQuantizer d R hR k v‖ ≤ R := by
  have hm : ballQuantizer d R hR k v ∈ Metric.closedBall 0 R :=
    SimpleFunc.approxOn_mem measurable_id _ k v
  simpa [Metric.mem_closedBall, dist_zero_right] using hm

theorem ballQuantizer_tendsto (d : ℕ) (R : ℝ) (hR : 0 ≤ R) {v : Signal d}
    (hv : ‖v‖ ≤ R) : Tendsto (fun k => ballQuantizer d R hR k v) atTop (𝓝 v) := by
  have hv' : v ∈ Metric.closedBall (0 : Signal d) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hv
  exact SimpleFunc.tendsto_approxOn measurable_id _ (subset_closure hv')

theorem staticLaw_ae_bounded {d : ℕ} (σ : ℝ) {p : NonSignalingPolicy d}
    {R : ℝ} (h : BoundedStaticActions p R) :
    ∀ᵐ s ∂staticLaw σ p, ‖s.2.1‖ ≤ R ∧ ‖s.2.2‖ ≤ R := by
  have ha : MeasurableSet {uv : ActionPair d | ‖uv.1‖ ≤ R ∧ ‖uv.2‖ ≤ R} :=
    (measurableSet_le (measurable_norm.comp measurable_fst) measurable_const).inter
      (measurableSet_le (measurable_norm.comp measurable_snd) measurable_const)
  exact Measure.ae_compProd_of_ae_ae (measurable_snd ha) (ae_of_all _ h)

private theorem staticLaw_envelope_integral_finite {d : ℕ} (σ t R : ℝ)
    (p : NonSignalingPolicy d) :
    (∫⁻ s, physicalPayoffEnvelope R t s.1 ∂staticLaw σ p) ≠ ⊤ := by
  have hmap : (staticLaw σ p).map Prod.fst = referenceLaw d σ :=
    Measure.fst_compProd (referenceLaw d σ) p.joint
  have h := lintegral_map (μ := staticLaw σ p) (measurable_physicalPayoffEnvelope d R t)
    (measurable_fst : Measurable (Prod.fst : Transcript d → InputPair d))
  rw [← h, hmap]
  exact (physicalPayoffEnvelope_integral_lt_top d R σ t).ne

set_option maxHeartbeats 900000 in
/-- Quantizing both actions on the closed ball converges in physical Gaussian cost. -/
theorem ballQuantizer_policyCost_tendsto {d : ℕ} {σ t R : ℝ} {p : NonSignalingPolicy d}
    (ht : 0 ≤ t) (hR : 0 ≤ R) (hp : BoundedStaticActions p R) :
    Tendsto (fun k => policyCost σ t
      (p.postprocess (ballQuantizer d R hR k) (ballQuantizer d R hR k)
        (ballQuantizer d R hR k).measurable (ballQuantizer d R hR k).measurable))
      atTop (𝓝 (policyCost σ t p)) := by
  let Q := ballQuantizer d R hR
  let F (k : ℕ) (s : Transcript d) := physicalPayoff t s.1 (Q k s.2.1, Q k s.2.2)
  let E (s : Transcript d) := physicalPayoffEnvelope R t s.1
  have hF (k : ℕ) : Measurable (F k) := by
    have hu : Measurable (fun s : Transcript d => Q k s.2.1) :=
      (Q k).measurable.comp (measurable_fst.comp measurable_snd)
    have hv : Measurable (fun s : Transcript d => Q k s.2.2) :=
      (Q k).measurable.comp (measurable_snd.comp measurable_snd)
    let G : Transcript d → Transcript d := fun s => (s.1, (Q k s.2.1, Q k s.2.2))
    have hm : Measurable G := measurable_fst.prodMk (hu.prodMk hv)
    change Measurable ((fun s : Transcript d => physicalPayoff t s.1 s.2) ∘ G)
    exact (measurable_physicalPayoff d t).comp hm
  have hlim : Tendsto (fun k => ∫⁻ s, F k s ∂staticLaw σ p) atTop
      (𝓝 (∫⁻ s, physicalPayoff t s.1 s.2 ∂staticLaw σ p)) := by
    refine tendsto_lintegral_of_dominated_convergence (F := F) E hF
      (fun k => ae_of_all _ fun s => physicalPayoff_le_envelope hR
        (ballQuantizer_bound d R hR k s.2.1) (ballQuantizer_bound d R hR k s.2.2))
      (staticLaw_envelope_integral_finite σ t R p) ?_
    filter_upwards [staticLaw_ae_bounded σ hp] with s hs
    have hu := ballQuantizer_tendsto d R hR hs.1
    have hv := ballQuantizer_tendsto d R hR hs.2
    have hpair : Tendsto (fun k => (s.1, (Q k s.2.1, Q k s.2.2))) atTop (𝓝 s) :=
      tendsto_const_nhds.prodMk_nhds (hu.prodMk_nhds hv)
    let G : Transcript d → ℝ≥0∞ := fun a => physicalPayoff t a.1 a.2
    have hG : ContinuousAt G s := (continuous_physicalPayoff ht).continuousAt
    change Tendsto (G ∘ (fun k => (s.1, (Q k s.2.1, Q k s.2.2)))) atTop (𝓝 (G s))
    exact hG.tendsto.comp hpair
  rw [staticLaw_physicalPayoff_integral] at hlim
  refine hlim.congr (fun k => ?_)
  exact (postprocess_cost_lintegral (d := d) σ t p (f := Q k) (g := Q k)
    (Q k).measurable (Q k).measurable).symm

/-- Local finite-range maps give joint support in the product of their ranges. -/
theorem postprocess_mem_finite_alphabet {d : ℕ} (p : NonSignalingPolicy d)
    (f g : SimpleFunc (Signal d) (Signal d)) (xy : InputPair d) :
    ∀ᵐ uv ∂(p.postprocess f g f.measurable g.measurable).joint xy,
      uv ∈ (f.range.product g.range : Set (ActionPair d)) := by
  let U (uv : ActionPair d) := (f uv.1, g uv.2)
  have hU : Measurable U :=
    (f.measurable.comp measurable_fst).prodMk (g.measurable.comp measurable_snd)
  rw [p.postprocess_joint f.measurable g.measurable, Kernel.map_apply p.joint hU xy]
  let S : Set (ActionPair d) := ↑(f.range.product g.range)
  have hs : MeasurableSet S := (f.range.product g.range).finite_toSet.measurableSet
  exact (ae_map_iff (μ := p.joint xy) hU.aemeasurable hs).2 (ae_of_all _ (fun uv =>
    Finset.mem_product.mpr ⟨SimpleFunc.mem_range_self f uv.1, SimpleFunc.mem_range_self g uv.2⟩))


#print axioms continuous_physicalPayoff
#print axioms ballQuantizer_policyCost_tendsto
#print axioms postprocess_mem_finite_alphabet

end Journal.Gaussian
