import ReadoutSum.Finite
import RareReadout.WindowReal

namespace Journal.ReadoutSum

open Journal.Gaussian Journal.Coarse Journal.SectorEffort Journal.ActiveBins Journal.TotalEffort
  Journal.QuantumGeometry Journal.RareReadout Journal.Window MeasureTheory Set
open scoped BigOperators

noncomputable section

variable {d n : ℕ} {s ρ σ η ε t ζ : ℝ}

/-- The real shifted radial readout charged to a fine cell, summed over its active bins. -/
abbrev cellIntegrand (p : FiniteQuantumPolicy d n) (F : FineSectors d s ρ σ η ε t ζ)
    (κ B : ℝ) (i : F.Index) (y : Signal d) : ℝ :=
  ∑ j, shiftedReadoutIntegrand σ p (F.mark i) (activeSet F κ i j) (F.center i)
    (radialReadout B ‖F.center i‖ (unitDirection (F.center i))) y

private theorem height_smul_direction (F : FineSectors d s ρ σ η ε t ζ) (i : F.Index) :
    ‖F.center i‖ • unitDirection (F.center i) = F.center i := by
  simp only [unitDirection, smul_smul, mul_inv_cancel₀ (F.center_norm_pos i).ne', one_smul]

private theorem bin_integrand_integrableOn (p : FiniteQuantumPolicy d n)
    (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index) (j : ActiveIndex F κ i)
    (W : Set (Signal d)) {B : ℝ} (hB : ‖F.center i‖ ≤ B) :
    IntegrableOn (shiftedReadoutIntegrand σ p (F.mark i) (activeSet F κ i j) (F.center i)
      (radialReadout B ‖F.center i‖ (unitDirection (F.center i)))) W := by
  have hi := radial_shiftedReadout_integrableOn σ p (F.mark_measurable i)
    (activeSet_measurable F κ i j) W (norm_unitDirection (F.center_norm_pos i)) (norm_nonneg _) hB
  simpa only [height_smul_direction F i] using hi

/-- The sum is integrable on any observation window. -/
theorem cellIntegrand_integrableOn (p : FiniteQuantumPolicy d n)
    (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index) (W : Set (Signal d))
    {B : ℝ} (hB : ‖F.center i‖ ≤ B) : IntegrableOn (cellIntegrand p F κ B i) W :=
  integrable_finsetSum Finset.univ fun j _ => bin_integrand_integrableOn p F κ i j W hB

theorem cellIntegrand_nonneg (p : FiniteQuantumPolicy d n)
    (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index) {B : ℝ}
    (hB : ‖F.center i‖ ≤ B) (y : Signal d) : 0 ≤ cellIntegrand p F κ B i y := by
  apply Finset.sum_nonneg
  intro j _
  have hj := radial_shiftedReadout_nonneg σ p (T := activeSet F κ i j) (F.mark_measurable i)
    (norm_unitDirection (F.center_norm_pos i)) (norm_nonneg _) hB y
  simpa only [height_smul_direction F i] using hj

/-- Arbitrary measurable observation windows with a common distance and
shifted Gaussian mass bound give a real lower readout bound for the original
physical tracking of all fine cells. -/
theorem shifted_readout_sum_le_tracking (p : FiniteQuantumPolicy d n)
    (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    (hm : FiniteActionMoments σ p.toNonSignaling)
    (W : F.Index → Set (Signal d)) {R B ξ : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hcenter : ∀ i, ‖F.center i‖ ≤ B) (hW : ∀ i, MeasurableSet (W i))
    (hdist : ∀ i, ∀ y ∈ W i, dist y (F.center i) ≤ 2 * R)
    (hmass : ∀ i, (∫ y in W i, (noiseLikelihood (y - F.center i)).toReal) ≤ t ^ (1 - ξ)) :
    let b := SignalGrid.gridConstant d * t ^ ζ
    likelihoodFactor (2 * R) b * (∑ i, ∫ y in W i, cellIntegrand p F κ B i y) ≤
      (∑ i, ∫ q in F.event i, ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p.toNonSignaling) +
        4 * B * b * discardedProbability σ t p.toNonSignaling * t ^ (1 - ξ) := by
  let b := SignalGrid.gridConstant d * t ^ ζ
  let τ := t ^ (1 - ξ)
  let D := 4 * B * b * τ
  let f (i : F.Index) (j : ActiveIndex F κ i) :=
    shiftedReadoutIntegrand σ p (F.mark i) (activeSet F κ i j) (F.center i)
      (radialReadout B ‖F.center i‖ (unitDirection (F.center i)))
  have hP : 0 < rareMassScale σ t := sourceMass_pos σ (Localization.observationScale_parameters ht ht₁).1
  have hgrid : 0 ≤ SignalGrid.gridConstant d := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hb : 0 ≤ b := mul_nonneg hgrid (Real.rpow_nonneg ht.le _)
  have hcoef : 0 ≤ 4 * B * b := mul_nonneg (mul_nonneg (by norm_num) hB) hb
  have hD : 0 ≤ D := mul_nonneg hcoef (Real.rpow_nonneg ht.le _)
  have hrow (i : F.Index) (j : ActiveIndex F κ i) :
      likelihoodFactor (2 * R) b * (∫ y in W i, f i j y) ≤
        (∫ q in binEvent F κ i j, ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p.toNonSignaling) +
          D * (binProbability F κ i j * (rowState p F κ i j).trace.re) := by
    let H := ‖F.center i‖
    let e := unitDirection (F.center i)
    let M := binProbability F κ i j * (rowState p F κ i j).trace.re
    let N := ∫ y in W i, (noiseLikelihood (y - F.center i)).toReal
    have hc : H • e = F.center i := height_smul_direction F i
    have hu (m : Comparison.SenderMark d) (hm : m ∈ F.mark i ∩ Prod.fst ⁻¹' activeSet F κ i j) :
        ‖m.2 - H • e‖ ≤ b := by
      rw [hc, ← dist_eq_norm]
      exact bin_center_dist_le (F.bins i.1) i.2 (F.mark_signal_mem_bin hm.1)
    have hy (y : Signal d) (hy : y ∈ W i) : ‖y - H • e‖ ≤ 2 * R := by
      rw [hc, ← dist_eq_norm]
      exact hdist i y hy
    have h := radial_readout_le_windowTrackingOn_real σ p hm (F.mark_measurable i)
      (activeSet_measurable F κ i j) (hW i) (norm_unitDirection (F.center_norm_pos i))
      (norm_nonneg _) (hcenter i) (mul_nonneg (by norm_num) hR) hb hu hy
    rw [hc, ← binEvent_eq_preimage] at h
    have hM : 0 ≤ M := by
      dsimp only [M]
      rw [binEvent_mass p F κ ht hP]
      exact measureReal_nonneg
    have hN : 0 ≤ N := integral_nonneg fun _ => ENNReal.toReal_nonneg
    have hE : 2 * (B + H) * b * M * N ≤ D * M := by
      have hH : H ≤ B := hcenter i
      calc
        _ ≤ 4 * B * b * M * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hH]) hb) hM) hN
        _ ≤ 4 * B * b * M * τ := mul_le_mul_of_nonneg_left (hmass i) (mul_nonneg hcoef hM)
        _ = D * M := by dsimp only [D]; ring
    exact h.trans (add_le_add (le_refl _) hE)
  have hsum := sum_bin_estimates_le p F κ ht hP hm (fun i j => ∫ y in W i, f i j y) hD hrow
  have hi (i : F.Index) :
      (∫ y in W i, cellIntegrand p F κ B i y) = ∑ j, ∫ y in W i, f i j y :=
    integral_finsetSum Finset.univ fun j _ => bin_integrand_integrableOn p F κ i j (W i) (hcenter i)
  change likelihoodFactor (2 * R) b * (∑ i, ∫ y in W i, cellIntegrand p F κ B i y) ≤ _
  simp_rw [hi]
  exact hsum.trans_eq (by dsimp only [D, τ]; ring)

end

end Journal.ReadoutSum
