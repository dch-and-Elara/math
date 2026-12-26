import SectorGrid.Reduction
import QuantumGeometry.Bins
import RateBridge.Asymptotics

namespace Journal.SectorEffort

open Gaussian Gaussian.Threshold Profitable SectorGrid QuantumGeometry QuantumBins Annulus RateBridge
open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators Function

noncomputable section

/-- Fine signal bins over the coarse sectors, using their actual retained transcript events. -/
structure FineSectors (d : ℕ) (s ρ σ η ε t ζ : ℝ) where
  sectors : Sectors d s ρ
  bins : ∀ i : Fin sectors.count, Bins (sectorEvent sectors i σ η ε t) (t ^ ζ) (t ^ (2 * ζ))

namespace FineSectors

variable {d : ℕ} {s ρ σ η ε t ζ : ℝ} (F : FineSectors d s ρ σ η ε t ζ)

abbrev Index := Σ i : Fin F.sectors.count, Fin (F.bins i).count

def event (k : F.Index) : Set (Transcript d) :=
  sectorEvent F.sectors k.1 σ η ε t ∩ transmitted ⁻¹' (F.bins k.1).cell k.2

def representative (k : F.Index) : Transcript d := (F.bins k.1).representative k.2

abbrev center (k : F.Index) : Signal d := (F.bins k.1).center k.2

theorem representative_mem (k : F.Index) : F.representative k ∈ F.event k :=
  (F.bins k.1).representative_mem k.2

theorem center_norm_pos (k : F.Index) : 0 < ‖F.center k‖ :=
  (positive_effort_norms ((mem_profitableEvent.mp
    (mem_retainedEvent.mp (F.representative_mem k).1.1).1).2.2)).1

theorem center_direction (k : F.Index) (hR : 0 < observationScale t) (hε : 0 ≤ ε) :
    ‖unitDirection (F.center k)‖ = 1 ∧
      dist (F.center k) ((signalRadius σ * observationScale t) • unitDirection (F.center k)) ≤
        3 * ε * observationScale t :=
  retained_direction_geometry hR hε (F.representative_mem k).1.1

theorem event_measurable (k : F.Index) : MeasurableSet (F.event k) :=
  (sectorEvent_measurable F.sectors k.1 σ η ε t).inter
    (((F.bins k.1).measurable_cell k.2).preimage measurable_transmitted)

theorem tracking_nonneg (p : NonSignalingPolicy d) (k : F.Index) :
    0 ≤ ∫ q in F.event k, ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p :=
  setIntegral_nonneg (F.event_measurable k) fun _ _ => sq_nonneg _

theorem event_pairwiseDisjoint : Pairwise (Disjoint on F.event) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ hkl
  apply Set.disjoint_left.mpr
  intro q hq hq'
  by_cases hij : i = j
  · subst j
    have hne : k ≠ l := fun h => hkl (by subst l; rfl)
    exact Set.disjoint_left.mp ((F.bins i).disjoint hne) hq.2 hq'.2
  · exact Set.disjoint_left.mp (F.sectors.disjoint hij) hq.1.2 hq'.1.2

def keptEvent : Set (Transcript d) := ⋃ k : F.Index, F.event k

def omittedEvent : Set (Transcript d) := ⋃ i, (F.bins i).omitted

theorem omittedEvent_measurable : MeasurableSet F.omittedEvent :=
  MeasurableSet.iUnion fun i => (F.bins i).omitted_measurable

private theorem sector_subset_kept (i : Fin F.sectors.count) :
    sectorEvent F.sectors i σ η ε t ⊆ F.sectors.keptEvent t (retainedEvent d σ η ε t) :=
  fun _ hq => ⟨hq.1, mem_iUnion.mpr ⟨i, hq.2⟩⟩

theorem kept_subset_sectors : F.keptEvent ⊆ F.sectors.keptEvent t (retainedEvent d σ η ε t) :=
  iUnion_subset fun k _ hq => F.sector_subset_kept k.1 hq.1

theorem kept_union_omitted :
    F.keptEvent ∪ F.omittedEvent = F.sectors.keptEvent t (retainedEvent d σ η ε t) := by
  ext q
  constructor
  · rintro (hq | hq)
    · exact F.kept_subset_sectors hq
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      exact F.sector_subset_kept i hi.1
  · intro hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq.2
    have hA : q ∈ sectorEvent F.sectors i σ η ε t := ⟨hq.1, hi⟩
    by_cases hB : transmitted q ∈ (F.bins i).region
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hB
      exact Or.inl (mem_iUnion.mpr ⟨⟨i, k⟩, hA, hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i, hA, hB⟩)

theorem kept_disjoint_omitted : Disjoint F.keptEvent F.omittedEvent := by
  apply Set.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨⟨i, k⟩, hk⟩ := mem_iUnion.mp hq
  obtain ⟨j, hj⟩ := mem_iUnion.mp hq'
  by_cases hij : i = j
  · subst j
    exact hj.2 (mem_iUnion.mpr ⟨k, hk.2⟩)
  · exact Set.disjoint_left.mp (F.sectors.disjoint hij) hk.1.2 hj.1.2

theorem tracking_sum_le (p : NonSignalingPolicy d) (hp : FiniteActionMoments σ p) :
    (∑ k : F.Index, ∫ q in F.event k, ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p) ≤
      ∫ q in F.sectors.keptEvent t (retainedEvent d σ η ε t),
        ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p := by
  have hint : Integrable (fun q => ‖q.2.1 - q.2.2‖ ^ 2) (actualLaw σ p) :=
    ((Coarse.actual_memLp_outputs σ p hp).1.sub
      (Coarse.actual_memLp_outputs σ p hp).2).integrable_norm_pow (by decide)
  rw [← integral_iUnion_fintype F.event_measurable F.event_pairwiseDisjoint (fun _ => hint.restrict)]
  exact setIntegral_mono_set hint.restrict (ae_of_all _ fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hq => F.kept_subset_sectors hq)

theorem effort_split (p : NonSignalingPolicy d) (hp : FiniteActionMoments σ p) :
    effortOn σ p (F.sectors.keptEvent t (retainedEvent d σ η ε t)) =
      (∑ k : F.Index, effortOn σ p (F.event k)) + effortOn σ p F.omittedEvent := by
  have hint := physicalPotential_integrable σ p hp
  unfold effortOn
  rw [← F.kept_union_omitted,
    setIntegral_union F.kept_disjoint_omitted F.omittedEvent_measurable hint.restrict hint.restrict]
  exact congrArg (· + _) <|
    integral_iUnion_fintype F.event_measurable F.event_pairwiseDisjoint (fun _ => hint.restrict)

end FineSectors

private theorem eventually_count_bounds (d : ℕ) (σ : ℝ) (N : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ t in cheapLimit,
      (N : ℝ) ≤ t ^ (-(2 * ((d : ℝ) + 1) * ζ)) ∧
      (N : ℝ) * (binCountConstant d σ * observationScale t ^ d * t ^ (-((d : ℝ) * ζ))) ≤
        t ^ (-(2 * ((d : ℝ) + 1) * ζ)) := by
  let e := 2 * ((d : ℝ) + 1) * ζ
  let f := ((d : ℝ) + 2) * ζ
  have he : 0 < e := by dsimp [e]; positivity
  have hf : 0 < f := by dsimp [f]; positivity
  have h₁ : Tendsto (fun t => (N : ℝ) * t ^ e) cheapLimit (𝓝 0) := by
    simpa only [pow_zero, mul_one, mul_zero] using
      (rpow_mul_observationScale_pow_tendsto he 0).const_mul (N : ℝ)
  have h₂ : Tendsto (fun t => ((N : ℝ) * binCountConstant d σ) *
      (t ^ f * observationScale t ^ d)) cheapLimit (𝓝 0) := by
    simpa only [mul_zero] using
      (rpow_mul_observationScale_pow_tendsto hf d).const_mul ((N : ℝ) * binCountConstant d σ)
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  filter_upwards [h₁.eventually (gt_mem_nhds zero_lt_one),
    h₂.eventually (gt_mem_nhds zero_lt_one), ht0] with t h₁t h₂t ht
  change _ ≤ t ^ (-e) ∧ _ ≤ t ^ (-e)
  rw [Real.rpow_neg ht.le, ← one_div]
  have htE := Real.rpow_pos_of_pos ht e
  refine ⟨(le_div_iff₀ htE).2 h₁t.le, (le_div_iff₀ htE).2 ?_⟩
  have hfe : f = -((d : ℝ) * ζ) + e := by dsimp [f, e]; ring
  rw [hfe, Real.rpow_add ht] at h₂t
  convert h₂t.le using 1; ring

/-- Physical reduction on actual fine bins. Parameters for the coarse sectors are
chosen before the fine mesh and error tolerances. The loss on omitted coarse sectors
is absorbed by the prefactor, and the loss within the sectors by the additive error. -/
theorem eventually_physical_reduction_fine_bins (d : ℕ) {σ Δ ρ : ℝ}
    (hσ : 1 / 2 < σ) (hΔ : 0 < Δ) (hΔ₁ : Δ < 1) (hρ : 0 < ρ) :
    ∃ η > (0 : ℝ), η < 1 ∧ ∃ b > (0 : ℝ), 1 < crossoverSlope σ - b ∧
      ∃ s > (0 : ℝ), ∃ N : ℕ,
        ∀ ζ > (0 : ℝ), ∀ γ > (0 : ℝ), ∀ ε > (0 : ℝ), ε < 1 / 8 →
          ∀ δ > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
            ∃ F : FineSectors d s ρ σ η ε t ζ, F.sectors.count ≤ N ∧
              (F.sectors.count : ℝ) ≤ t ^ (-(2 * ((d : ℝ) + 1) * ζ)) ∧
              (Fintype.card F.Index : ℝ) ≤ t ^ (-(2 * ((d : ℝ) + 1) * ζ)) ∧
              EffortRetention F.sectors σ Δ t p (retainedEvent d σ η ε t) ∧
              ∀ W : Set (Signal d), MeasurableSet W →
                W ⊆ radialAnnulus d (observationScale t) (crossoverSlope σ - b) (crossoverSlope σ + b) →
                (1 - Δ) * ((affineValue d σ t).toReal - (policyCost σ t p).toReal +
                  (1 - min (δ / 2) (1 / 2)) * (centralReceiverSquare p W).toReal +
                  (∑ k : F.Index, ∫ q in F.event k, ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p)) ≤
                    t * (∑ k : F.Index, effortOn σ p (F.event k)) + δ * (t * rareMassScale σ t) := by
  obtain ⟨η, hη, hη', b, hb, hb', s, hs, N, hred⟩ := physical_reduction_sectors d hσ hΔ hρ
  refine ⟨η, hη, hη', b, hb, hb', s, hs, N, ?_⟩
  intro ζ hζ γ hγ ε hε hε' δ hδ
  let δ₀ := min (δ / 2) (1 / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hδ) (by norm_num)
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  filter_upwards [hred γ hγ ε hε hε' δ₀ hδ₀,
    eventually_near_retained_sector_bins d hσ hγ hζ (half_pos hδ) N,
    eventually_count_bounds d σ N hζ, ht0,
    observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
    rareMassScale_eventually_pos σ] with t hcoarse hfine hcard ht hR hP
  intro p hp
  obtain ⟨C, hC, hret, hbase⟩ := hcoarse p hp
  obtain ⟨B, hB, homb⟩ := hfine η ε p C.count (fun i => sectorEvent C i σ η ε t) hε' hp hC
    fun i => ⟨sectorEvent_measurable C i σ η ε t, sectorEvent_subset C i σ η ε t⟩
  let F : FineSectors d s ρ σ η ε t ζ := ⟨C, B⟩
  have hfactor : 0 ≤ binCountConstant d σ * observationScale t ^ d * t ^ (-((d : ℝ) * ζ)) := by
    have hg : 0 ≤ SignalGrid.gridConstant d :=
      (Real.sqrt_nonneg _).trans (le_max_left _ _)
    have hr := sourceRadius_pos σ
    unfold binCountConstant
    positivity
  have hF : (Fintype.card F.Index : ℝ) ≤ t ^ (-(2 * ((d : ℝ) + 1) * ζ)) := by
    calc
      (Fintype.card F.Index : ℝ) = ∑ i : Fin C.count, ((B i).count : ℝ) := by
        simp only [FineSectors.Index, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum, F]
      _ ≤ ∑ _i : Fin C.count, binCountConstant d σ * observationScale t ^ d * t ^ (-((d : ℝ) * ζ)) :=
        Finset.sum_le_sum fun i _ => (hB i).1
      _ = (C.count : ℝ) * (binCountConstant d σ * observationScale t ^ d * t ^ (-((d : ℝ) * ζ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (binCountConstant d σ * observationScale t ^ d * t ^ (-((d : ℝ) * ζ))) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC) hfactor
      _ ≤ _ := hcard.2
  refine ⟨F, hC, (Nat.cast_le.mpr hC).trans hcard.1, hF, hret, ?_⟩
  intro W hW hWa
  let G := retainedEvent d σ η ε t
  let ω := 1 - Δ
  have hω : 0 ≤ ω := sub_nonneg.mpr hΔ₁.le
  have hω₁ : ω ≤ 1 := sub_le_self _ hΔ.le
  have htrack := F.tracking_sum_le p hp.moments
  have hkeep := mul_le_mul_of_nonneg_left hret.kept_ge ht.le
  have hfineSplit := congrArg (t * ·) (F.effort_split p hp.moments)
  have hom : t * effortOn σ p F.omittedEvent ≤ (δ / 2) * (t * rareMassScale σ t) := by
    calc
      _ ≤ (δ / 2) * t * rareMassScale σ t := homb
      _ = _ := by ring
  have herror : ω * (δ₀ * (t * rareMassScale σ t)) ≤ (δ / 2) * (t * rareMassScale σ t) := by
    have htp := (mul_pos ht hP).le
    calc
      _ ≤ 1 * (δ₀ * (t * rareMassScale σ t)) :=
        mul_le_mul_of_nonneg_right hω₁ (mul_nonneg hδ₀.le htp)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) htp
  change ω * (_ + (1 - δ₀) * _ + _) ≤ _
  calc
    _ ≤ ω * ((affineValue d σ t).toReal - (policyCost σ t p).toReal +
        (1 - δ₀) * (centralReceiverSquare p W).toReal +
        (∫ q in C.keptEvent t G, ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right htrack _) hω
    _ ≤ ω * (t * effortOn σ p (C.keptEvent t G) + δ₀ * (t * rareMassScale σ t) +
        t * effortOn σ p (C.omittedEvent t G)) := mul_le_mul_of_nonneg_left (hbase W hW hWa) hω
    _ = t * (ω * effortOn σ p G) + ω * (δ₀ * (t * rareMassScale σ t)) := by
      rw [← hret.split]
      ring
    _ ≤ t * effortOn σ p (C.keptEvent t G) + (δ / 2) * (t * rareMassScale σ t) :=
      add_le_add hkeep herror
    _ ≤ _ := by linarith only [hfineSplit, hom]

#print axioms FineSectors.representative_mem
#print axioms FineSectors.center_norm_pos
#print axioms FineSectors.center_direction
#print axioms FineSectors.event_measurable
#print axioms FineSectors.tracking_nonneg
#print axioms FineSectors.event_pairwiseDisjoint
#print axioms FineSectors.omittedEvent_measurable
#print axioms FineSectors.kept_subset_sectors
#print axioms FineSectors.kept_union_omitted
#print axioms FineSectors.kept_disjoint_omitted
#print axioms FineSectors.tracking_sum_le
#print axioms FineSectors.effort_split
#print axioms eventually_physical_reduction_fine_bins

end
end Journal.SectorEffort
