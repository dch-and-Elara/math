import SectorGrid.Sectors
import Gaussian.PhysicalReduction

namespace Journal.SectorGrid

open Gaussian Profitable Annulus MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

/-- Sectorized physical reduction. After selecting the sectors, the window can
be chosen within the original central annulus. The only additional term on the
right is the actual tariff-weighted potential on the omitted transcripts. -/
theorem physical_reduction_sectors (d : ℕ) {σ Δ ρ : ℝ} (hσ : 1 / 2 < σ)
    (hΔ : 0 < Δ) (hρ : 0 < ρ) :
    ∃ η > (0 : ℝ), η < 1 ∧ ∃ b > (0 : ℝ), 1 < crossoverSlope σ - b ∧
      ∃ s > (0 : ℝ), ∃ N : ℕ,
        ∀ γ > (0 : ℝ), ∀ ε > (0 : ℝ), ε < 1 / 8 → ∀ δ > (0 : ℝ), ∀ᶠ t in cheapLimit,
          ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
            let G := retainedEvent d σ η ε t
            ∃ C : Sectors d s ρ, C.count ≤ N ∧ EffortRetention C σ Δ t p G ∧
              ∀ W : Set (Signal d), MeasurableSet W →
                W ⊆ radialAnnulus d (observationScale t) (crossoverSlope σ - b) (crossoverSlope σ + b) →
                (affineValue d σ t).toReal - (policyCost σ t p).toReal +
                  (1 - δ) * (centralReceiverSquare p W).toReal +
                  (∫ q in C.keptEvent t G, ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p) ≤
                    t * effortOn σ p (C.keptEvent t G) + δ * (t * rareMassScale σ t) +
                    t * effortOn σ p (C.omittedEvent t G) := by
  obtain ⟨η, hη, hη', b, hb, hb', hred⟩ := physical_reduction d hσ
  obtain ⟨s, hs, N, hsectors⟩ := exists_effort_sectors d hσ hΔ hρ
  refine ⟨η, hη, hη', b, hb, hb', s, hs, N, ?_⟩
  intro γ hγ ε hε hε' δ hδ
  have htphys : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht' => ⟨ht, ht'⟩⟩
  filter_upwards [hred γ hγ ε hε hε' δ hδ, htphys] with t hbase ht
  intro p hp
  let G := retainedEvent d σ η ε t
  obtain ⟨C, hcount, hcover⟩ := hsectors η ε t hε' ht.1 ht.2 p hp.moments
  refine ⟨C, hcount, hcover, ?_⟩
  intro W hW hWa
  have hmain := hbase p hp W hW hWa
  change (affineValue d σ t).toReal - (policyCost σ t p).toReal +
      (1 - δ) * (centralReceiverSquare p W).toReal +
      (∫ q in G, ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p) ≤
        t * effortOn σ p G + δ * (t * rareMassScale σ t) at hmain
  have htrack : Integrable (fun q => ‖q.2.1 - q.2.2‖ ^ 2) (actualLaw σ p) :=
    ((Coarse.actual_memLp_outputs σ p hp.moments).1.sub
      (Coarse.actual_memLp_outputs σ p hp.moments).2).integrable_norm_pow (by decide)
  have hmono : (∫ q in C.keptEvent t G, ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p) ≤
      ∫ q in G, ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p :=
    setIntegral_mono_set htrack.restrict (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hq => hq.1)
  have hsplit := congrArg (fun v : ℝ => t * v) hcover.split
  rw [mul_add] at hsplit
  linarith only [hmain, hmono, hsplit]

#print axioms physical_reduction_sectors

end
end Journal.SectorGrid
