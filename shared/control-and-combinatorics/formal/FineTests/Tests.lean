import FineTests.Readout
import QuantumTest.Retained

namespace Journal.FineTests

open Gaussian Gaussian.Threshold Comparison SectorEffort QuantumGeometry QuantumTest Testing KernelBound
open MeasureTheory MeasureTheory.VectorMeasure Set Filter Metric
open scoped ENNReal Topology

noncomputable section

variable {d n : ℕ} {s ρ σ η ε t ζ β D : ℝ}

/-- A uniform fixed-observation tracking estimate on discarded marks whose
signals lie at distance at most `r * observationScale t` from a center. -/
def StaticWitness (d : ℕ) (σ t r β : ℝ) (p : NonSignalingPolicy d) : Prop :=
  ∀ c : Signal d, ∀ A : Set (SenderMark d), MeasurableSet A →
    A ⊆ Localization.discarded (affineSlope σ t) (observationScale t / 4) →
    (∀ m ∈ A, dist m.2 c ≤ r * observationScale t) →
    ∃ y ∈ ball c 1, staticTrackingOn σ p A y ≤ ENNReal.ofReal (rareMassScale σ t * t ^ β)

/-- The Born error of the selected sender marks in a source bin, weighted by
the full source probability of that bin. -/
def weightedBinError (σ : ℝ) (p : FiniteQuantumPolicy d n) (W : Set (SenderMark d))
    (T : Set (Signal d)) (E : QuantumMatrix n) : ℝ :=
  (sourceLaw d σ).real T *
    tracePair (retainedConditionalBin p.toFiniteQuantumMeasurements (sourceLaw d σ) W T) E

/-- A single receiver observation per sector and the readout on the original
receiver measure. The error bound holds with the same observation for all source bins. -/
def SectorTests (F : FineSectors d s ρ σ η ε t ζ) (p : FiniteQuantumPolicy d n) (β : ℝ) : Prop :=
  ∃ y : Fin F.sectors.count → Signal d,
    (∀ i, staticTrackingOn σ p.toNonSignaling (F.sectorMarks i) (y i) ≤
      ENNReal.ofReal (rareMassScale σ t * t ^ β)) ∧
    ∀ k : F.Index, ∀ T : Set (Signal d), MeasurableSet T →
      weightedBinError σ p (F.mark k) T (1 - p.bob.outcome (y k.1) (F.readout k)) ≤
        rareMassScale σ t * t ^ (β / 2)

/-- A binary test on the original receiver measure at one observation near
the midpoint of the two physical representatives. The first effect accepts the left bin. -/
def CrossSectorTest (F : FineSectors d s ρ σ η ε t ζ) (p : FiniteQuantumPolicy d n)
    (β : ℝ) (k l : F.Index) : Prop :=
  ∃ y ∈ ball (midpoint ℝ (F.center k) (F.center l)) 1,
    let E := p.bob.outcome y (readoutBall (F.center k) s (observationScale t))
    IsEffect E ∧
      ∀ T₁ T₂ : Set (Signal d), MeasurableSet T₁ → MeasurableSet T₂ →
        weightedBinError σ p (F.mark k) T₁ (1 - E) ≤ rareMassScale σ t * t ^ (β / 2) ∧
        weightedBinError σ p (F.mark l) T₂ E ≤ rareMassScale σ t * t ^ (β / 2)

private theorem weighted_error_le (p : FiniteQuantumPolicy d n) (y : Signal d)
    {A W : Set (SenderMark d)} {T U : Set (Signal d)} {gap : ℝ}
    (ht : 0 < t) (hP : 0 ≤ rareMassScale σ t)
    (htrack : staticTrackingOn σ p.toNonSignaling A y ≤ ENNReal.ofReal (rareMassScale σ t * t ^ β))
    (hW : MeasurableSet W) (hT : MeasurableSet T) (hU : MeasurableSet U) (hWA : W ⊆ A)
    (hsep : ∀ m ∈ W, ∀ v ∈ U, gap ≤ ‖m.2 - v‖ ^ 2) (hgap : t ^ (β / 2) ≤ gap) :
    weightedBinError σ p W T (p.bob.outcome y U) ≤ rareMassScale σ t * t ^ (β / 2) := by
  have h := retained_bin_test_error_le_rareMassScale_rpow σ p y ht.le htrack hW hT hU
    (fun m hm => hWA (show m ∈ W from hm.1)) (fun m hm v hv => hsep m hm.1 v hv)
  rw [mul_assoc] at h
  have hgap₀ : 0 < gap := (Real.rpow_pos_of_pos ht _).trans_le hgap
  apply le_of_mul_le_mul_left ?_ hgap₀
  calc
    gap * weightedBinError σ p W T (p.bob.outcome y U) ≤ rareMassScale σ t * t ^ β := h
    _ = rareMassScale σ t * (t ^ (β / 2) * t ^ (β / 2)) := by
      rw [← Real.rpow_add ht, add_halves]
    _ = t ^ (β / 2) * (rareMassScale σ t * t ^ (β / 2)) := mul_left_comm _ _ _
    _ ≤ gap * (rareMassScale σ t * t ^ (β / 2)) :=
      mul_le_mul_of_nonneg_right hgap (mul_nonneg hP (Real.rpow_nonneg ht.le _))

private theorem outcome_compl (p : FiniteQuantumPolicy d n) (y : Signal d)
    {U : Set (Signal d)} (hU : MeasurableSet U) :
    p.bob.outcome y Uᶜ = 1 - p.bob.outcome y U := by
  rw [VectorMeasure.of_compl hU, p.bob_total]

/-- The common observation for a sector serves all of its original receiver
readouts. Disjointness and measurability are `FineSectors.readout_pairwiseDisjoint`
and `FineSectors.readout_measurable`. -/
theorem sector_tests_at_scale (F : FineSectors d s ρ σ η ε t ζ) (p : FiniteQuantumPolicy d n)
    (hσ : 1 / 2 < σ) (hD : 0 < D) (hD' : signalRadius σ * D < 2)
    (hρ : ρ ≤ observationMargin σ D)
    (ht : 0 < t) (hR : 0 < observationScale t) (hP : 0 ≤ rareMassScale σ t)
    (hw : SignalGrid.gridConstant d * t ^ ζ ≤ observationMargin σ D * observationScale t)
    (hrate : t ^ (β / 2) ≤ (t ^ (2 * ζ) / 2) ^ 2)
    (htrack : StaticWitness d σ t (noiseRadius σ D) β p.toNonSignaling) : SectorTests F p β := by
  have hsector (i : Fin F.sectors.count) : ∃ y,
      staticTrackingOn σ p.toNonSignaling (F.sectorMarks i) y ≤
        ENNReal.ofReal (rareMassScale σ t * t ^ β) := by
    obtain ⟨c, _, hc, _⟩ := sector_bins_observation_ball hσ hD hD' hR F.sectors hρ i (F.bins i) hw
    obtain ⟨y, _, hy⟩ := htrack c (F.sectorMarks i) (F.sectorMarks_measurable i)
      (F.sectorMarks_subset_discarded i) (fun m hm => hc m.2 (F.sectorMarks_signal_mem_region hm))
    exact ⟨y, hy⟩
  choose y hy using hsector
  refine ⟨y, hy, ?_⟩
  intro k T hT
  rw [← outcome_compl p _ (F.readout_measurable k)]
  exact weighted_error_le p _ ht hP (hy k.1) (F.mark_measurable k) hT
    (F.readout_measurable k).compl (F.mark_subset_sectorMarks k)
    (fun _ hm _ hv => F.readout_miss_sq ht.le hm hv) hrate

/-- Directionally conflicting bins in different sectors admit a common
observation, with one actual effect witnessing both conditional test errors. -/
theorem cross_sector_test_at_scale (F : FineSectors d s ρ σ η ε t ζ) (p : FiniteQuantumPolicy d n)
    (hσ : 1 / 2 < σ) (hD : 0 < D) (hD' : signalRadius σ * D < 2)
    (hs : 0 < s) (hε₀ : 0 ≤ ε) (hε : ε ≤ observationMargin σ D)
    (ht : 0 < t) (hR : 0 < observationScale t) (hP : 0 ≤ rareMassScale σ t)
    (hw : SignalGrid.gridConstant d * t ^ ζ ≤ min (observationMargin σ D) (s / 8) * observationScale t)
    (hrate : t ^ (β / 2) ≤ (s / 8 * observationScale t) ^ 2)
    (htrack : StaticWitness d σ t (noiseRadius σ D) β p.toNonSignaling)
    (k l : F.Index) (hkl : k.1 ≠ l.1)
    (hchord : dist (unitDirection (F.center k)) (unitDirection (F.center l)) ≤ D) :
    CrossSectorTest F p β k l := by
  obtain ⟨hnear, _, _, hleft, hright⟩ := cross_sector_bin_tests hσ hD hD' hR hs hε₀ hε F.sectors hkl
    (F.bins k.1) k.2 (F.bins l.1) l.2 hw hw hchord
  let A := F.mark k ∪ F.mark l
  let c := midpoint ℝ (F.center k) (F.center l)
  have hmnear (m : SenderMark d) (hm : m ∈ A) : dist m.2 c ≤ noiseRadius σ D * observationScale t := by
    exact hnear m.2 (hm.imp (F.mark_signal_mem_bin (k := k)) (F.mark_signal_mem_bin (k := l)))
  obtain ⟨y, hy, hsmall⟩ := htrack c A ((F.mark_measurable k).union (F.mark_measurable l))
    (union_subset (F.mark_subset_discarded k) (F.mark_subset_discarded l)) hmnear
  have hU := readoutBall_measurable (F.center k) s (observationScale t)
  refine ⟨y, hy, bob_outcome_effect p.toFiniteQuantumMeasurements y hU, ?_⟩
  intro T₁ T₂ hT₁ hT₂
  constructor
  · rw [← outcome_compl p y hU]
    exact weighted_error_le p y ht hP hsmall (F.mark_measurable k) hT₁ hU.compl subset_union_left
      (fun m hm v hv => hleft m.2 (F.mark_signal_mem_bin hm) v hv) hrate
  · exact weighted_error_le p y ht hP hsmall (F.mark_measurable l) hT₂ hU subset_union_right
      (fun m hm v hv => hright m.2 (F.mark_signal_mem_bin hm) v hv) hrate

private theorem eventually_rpow_le_const {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ t in cheapLimit, t ^ a ≤ C := by
  have ht : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpow : Tendsto (fun t : ℝ => t ^ a) cheapLimit (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne', Function.comp_def] using
      (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp ht
  exact hpow.eventually (ge_mem_nhds hC)

private theorem eventually_fine_gap (hζ : 8 * ζ < β) :
    ∀ᶠ t in cheapLimit, t ^ (β / 2) ≤ (t ^ (2 * ζ) / 2) ^ 2 := by
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  filter_upwards [ht0, eventually_rpow_le_const (show 0 < β / 2 - 4 * ζ by linarith)
    (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht hsmall
  calc
    t ^ (β / 2) = t ^ (4 * ζ) * t ^ (β / 2 - 4 * ζ) := by
      rw [← Real.rpow_add ht, show 4 * ζ + (β / 2 - 4 * ζ) = β / 2 by ring]
    _ ≤ t ^ (4 * ζ) * (1 / 4) := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg ht.le _)
    _ = (t ^ (2 * ζ) / 2) ^ 2 := by
      have hsquare : (t ^ (2 * ζ)) ^ 2 = t ^ (4 * ζ) := by
        rw [← Real.rpow_natCast (t ^ (2 * ζ)) 2, ← Real.rpow_mul ht.le]
        congr 1
        norm_num
        ring
      rw [← hsquare]
      ring

/-- The same exponent and geometry bounds work for all measurement dimensions,
fixed positive coarse gaps, and sufficiently small fine meshes. -/
theorem eventually_fine_tests (d : ℕ) {σ γ D : ℝ}
    (hσ : 1 / 2 < σ) (hγ : 0 < γ) (hD : 0 < D) (hD' : signalRadius σ * D < 2) :
    ∃ ρ₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ β > (0 : ℝ),
      ∀ s > (0 : ℝ), ∀ ζ > (0 : ℝ), 8 * ζ < β →
        ∀ᶠ t in cheapLimit, ∀ (ρ η ε : ℝ), 0 < ρ → ρ ≤ ρ₀ → 0 ≤ ε → ε ≤ ε₀ →
          ∀ (n : ℕ) (p : FiniteQuantumPolicy d n), NearGain σ γ t p.toNonSignaling →
          ∀ F : FineSectors d s ρ σ η ε t ζ,
            SectorTests F p β ∧
              ∀ k l : F.Index, k.1 ≠ l.1 →
                dist (unitDirection (F.center k)) (unitDirection (F.center l)) ≤ D →
                CrossSectorTest F p β k l := by
  have hc := observation_constants hσ hD hD'
  obtain ⟨β, hβ, htest⟩ := eventually_exists_staticTrackingOn_le d
    (by linarith : 0 < σ) hγ hc.2.2.1 hc.2.2.2.1
  refine ⟨observationMargin σ D, hc.1, observationMargin σ D, hc.1, β, hβ, ?_⟩
  intro s hs ζ hζ hζβ
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  have hcoarseGap := eventually_rpow_le_const (half_pos hβ) (sq_pos_of_pos (by positivity : 0 < s / 8))
  filter_upwards [htest, eventually_bin_width_le d hc.1 hs hζ, eventually_fine_gap hζβ,
    hcoarseGap, observationScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ)), ht0,
    RateBridge.rareMassScale_eventually_pos σ] with t hsmall hwidth hfine hgap hR₁ ht hP
  intro ρ η ε _ hρ hε₀ hε n p hp F
  have htrack : StaticWitness d σ t (noiseRadius σ D) β p.toNonSignaling := hsmall _ hp
  have hR := hwidth.1
  have hw := hwidth.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
  refine ⟨sector_tests_at_scale F p hσ hD hD' hρ ht hR hP.le hw hfine htrack, ?_⟩
  intro k l hkl hchord
  have hcross : t ^ (β / 2) ≤ (s / 8 * observationScale t) ^ 2 :=
    hgap.trans (pow_le_pow_left₀ (by positivity) (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hR₁ (by positivity : 0 ≤ s / 8)) 2)
  exact cross_sector_test_at_scale F p hσ hD hD' hs hε₀ hε ht hR hP.le hwidth.2 hcross htrack k l hkl hchord

#print axioms weightedBinError
#print axioms SectorTests
#print axioms CrossSectorTest
#print axioms sector_tests_at_scale
#print axioms cross_sector_test_at_scale
#print axioms eventually_fine_tests

end
end Journal.FineTests
