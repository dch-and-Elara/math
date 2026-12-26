import Gaussian.Exclusion
import Gaussian.EffortLower
import SourceUpper.Tail

namespace Journal.Gaussian
open Coarse Comparison Filter Exclusion MeasureTheory SourceUpper Set
open scoped Topology

variable {d : ℕ}
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem integrated_subcritical_loss {σ ε t : ℝ} (hs : 1/2 < σ) (he : 0 < ε)
    (ht : 0 < t) (hr : 0 < observationScale t)
    (hL : 1 ≤ signalRadius σ/2 - ε)
    (haL : |affineSlope σ t| * (signalRadius σ/2-ε) ≤ 1/8)
    (p : NonSignalingPolicy d) (hm : FiniteActionMoments σ p) :
    let R := observationScale t
    let L := signalRadius σ/2 - ε
    let D := Coarse.discarded d (affineSlope σ t) (R/4)
    let B := rarePairEvent σ t (subcriticalPairs d σ (1/32) ε)
    let T := transcriptTail d L t
    let c := subcriticalGap σ ε
    discardedProbability σ t p * (c*t*R^2) ≤
      (∫ s in D, tailEffort t (affineSlope σ t) s ∂actualLaw σ p) +
        (actualLaw σ p).real B * ((1+L^2)*t*R^2) +
        2*t * (∫ s in D ∩ T, ‖s.1.1‖^2 ∂actualLaw σ p) := by
  let R := observationScale t
  let L := signalRadius σ/2 - ε
  let a := affineSlope σ t
  let D := Coarse.discarded d a (R/4)
  let B := rarePairEvent σ t (subcriticalPairs d σ (1/32) ε)
  let T := transcriptTail d L t
  let c := subcriticalGap σ ε
  let μ := actualLaw σ p
  let b := (1+L^2)*t*R^2
  have hB : MeasurableSet B := measurableSet_rarePairEvent (subcritical_compact _ _ _ _).measurableSet _ _
  have hT : MeasurableSet T := transcriptTail_measurable _ _ _
  have hD : MeasurableSet D := measurableSet_discarded _ _
  have hBD : D ∩ B = B := inter_eq_self_of_subset_right fun _ h => h.1
  have hX : Integrable (fun s => ‖s.1.1‖^2) μ :=
    (actual_memLp_source σ p).integrable_norm_pow (by decide)
  have hie := tailEffort_integrable σ t a p hm
  have hib : Integrable (B.indicator fun _ => b) μ := (integrable_const _).indicator hB
  have hit : Integrable (T.indicator fun s => 2*t * ‖s.1.1‖^2) μ :=
    (hX.const_mul _).indicator hT
  have h : (∫ _ in D, c*t*R^2 ∂μ) ≤
      ∫ s in D, (tailEffort t a s + B.indicator (fun _ => b) s +
        T.indicator (fun s => 2*t * ‖s.1.1‖^2) s) ∂μ := by
    apply setIntegral_mono_on (integrable_const _) ((hie.add hib).add hit).restrict hD
    intro s hd
    simp only [Pi.add_apply]
    have ha := (affineSlope_spec σ ht.le).1
    have htail : -(t * ‖s.1.1‖^2) ≤ tailEffort t a s := tailEffort_loss ht.le ha.1 ha.2 s
    have hc : c ≤ 1 := le_trans (show c ≤ 1/128 from min_le_left _ _) (by norm_num)
    have hc' := mul_le_mul_of_nonneg_right hc (mul_nonneg ht.le (sq_nonneg R))
    by_cases hst : s ∈ T
    · rw [indicator_of_mem hst]
      have hb : 0 ≤ B.indicator (fun _ => b) s :=
        indicator_nonneg (fun _ _ => by unfold b; positivity) _
      have hx : R ≤ ‖s.1.1‖ := (le_mul_of_one_le_left hr.le hL).trans hst
      have hx' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hx 2) ht.le
      linarith only [hc',htail,hb,hx']
    rw [indicator_of_notMem hst,add_zero]
    have hx : ‖s.1.1‖ ≤ L*R := le_of_not_ge hst
    by_cases hsb : s ∈ B
    · rw [indicator_of_mem hsb]
      have hx' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) ht.le
      unfold b
      linarith only [htail,hx',hc']
    rw [indicator_of_notMem hsb,add_zero]
    exact subcritical_pointwise hs he ht.le hr ha.1 ha.2 haL hd hx (fun hu => hsb ⟨hd,hu⟩)
  have hsum := integral_add (μ := μ.restrict D) (hie.add hib).restrict hit.restrict
  have hsum' := integral_add (μ := μ.restrict D) hie.restrict hib.restrict
  simp only [Pi.add_apply] at hsum hsum'
  rw [hsum,hsum',
    setIntegral_const,smul_eq_mul,setIntegral_indicator hB,hBD,setIntegral_const,smul_eq_mul,
    setIntegral_indicator hT,integral_const_mul] at h
  exact h

#print axioms integrated_subcritical_loss
end Journal.Gaussian
