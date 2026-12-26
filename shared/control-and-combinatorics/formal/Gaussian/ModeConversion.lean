import Gaussian.ClassicalReduction
import ModeUpper.Finite

namespace Journal.Gaussian
open Filter MeasureTheory Comparison Annulus Window WindowSeparation ModeUpper Replacement
open scoped ENNReal Topology Function

variable {d : ℕ}
set_option maxHeartbeats 500000

theorem real_mode_upper {σ ε t H δ b u : ℝ} {p : DeterministicPolicy d}
    {e : Signal d} {S : Set (Signal d)} (hb : b ≤ δ) (hd : δ < 1)
    (hr : rareTrackingOn σ p S (scaledWindow σ ε (observationScale t) e) ≠ ⊤)
    (hc : centralTrackingOn p (scaledWindow σ ε (observationScale t) e) ≠ ⊤)
    (hg : modeGain σ ε t H (1-δ) p e S ≤ ((u*t*rareMassScale σ t : ℝ) : EReal)) :
    effortGain σ t (fun _ => H • e) S -
        (rareTrackingOn σ p S (scaledWindow σ ε (observationScale t) e)).toReal -
        (1-b)*(centralTrackingOn p (scaledWindow σ ε (observationScale t) e)).toReal ≤
          u*(t*rareMassScale σ t) := by
  let W := scaledWindow σ ε (observationScale t) e
  let R := rareTrackingOn σ p S W
  let C := centralTrackingOn p W
  let F := effortGain σ t (fun _ => H • e) S
  have hm : ENNReal.ofReal (1-δ)*C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc
  have hn : R + ENNReal.ofReal (1-δ)*C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hr,hm⟩
  change (F : EReal) - ((R + ENNReal.ofReal (1-δ)*C : ℝ≥0∞) : EReal) ≤ _ at hg
  rw [← EReal.coe_ennreal_toReal hn,← EReal.coe_sub,EReal.coe_le_coe_iff,ENNReal.toReal_add hr hm,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hd.le)] at hg
  have h := mul_le_mul_of_nonneg_right hb (show 0 ≤ C.toReal from ENNReal.toReal_nonneg)
  change F - R.toReal - (1-b)*C.toReal ≤ _
  linarith only [hg,h]

theorem physical_windows (d : ℕ) {σ μ ρ : ℝ} (hs : 1/2 < σ) (hμ : 0 < μ) (hρ : 0 < ρ) :
    ∃ ε > (0 : ℝ), ∀ᶠ t in cheapLimit,
      ∀ (I : Type) [Fintype I] (e : I → Signal d), (∀ i, ‖e i‖ = 1) →
        (∀ i j, i ≠ j → μ ≤ dist (e i) (e j)) →
        let W := fun i => scaledWindow σ ε (observationScale t) (e i)
        (∀ i, MeasurableSet (W i)) ∧ Pairwise (Disjoint on W) ∧
          MeasurableSet (⋃ i, W i) ∧
          (⋃ i, W i) ⊆ radialAnnulus d (observationScale t)
            (crossoverSlope σ-ρ) (crossoverSlope σ+ρ) := by
  obtain ⟨ε,hε,h⟩ := crossoverWindow_eventually_annulus_disjoint d hs hμ hρ
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with t ht
  intro I _ e he hd W
  have hm : ∀ i, MeasurableSet (W i) := fun _ => crossoverWindow_measurable _ _ _ _
  exact ⟨hm,fun i j hij => ht.2 _ _ (he i) (he j) (hd i j hij),
    MeasurableSet.iUnion hm,Set.iUnion_subset fun i => ht.1 _ (he i)⟩

#print axioms real_mode_upper
#print axioms physical_windows
end Journal.Gaussian
