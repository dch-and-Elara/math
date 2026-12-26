import Concentration.Policy

namespace Journal.Concentration

open Gaussian Gaussian.Threshold MeasureTheory Metric Set Filter
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

private theorem tariff_div_floor_bound {ρ ζ η : ℝ} (hgap : ρ ^ 2 + 2 * ζ + η < 1) :
    ∃ δ > (0 : ℝ), ∀ᶠ R in atTop,
      tariff R ^ (1 - η) / (Real.exp (-(ρ * R + 1) ^ 2 / 2) * (tariff R ^ ζ) ^ 2)
        ≤ Real.exp (-δ * R) := by
  let δ := (1 - ρ ^ 2 - 2 * ζ - η) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((|ρ| + 1) / δ)]
    with R hR hlarge
  have hR₀ : 0 ≤ R := by linarith
  have hδR : |ρ| + 1 ≤ δ * R := by
    simpa only [mul_comm δ R] using (div_le_iff₀ hδ).mp hlarge
  have hlin : ρ * R + 1 / 2 ≤ δ * R ^ 2 := by
    calc
      _ ≤ (|ρ| + 1) * R := by linarith [mul_le_mul_of_nonneg_right (le_abs_self ρ) hR₀]
      _ ≤ _ := by
        simpa only [mul_assoc, pow_two] using mul_le_mul_of_nonneg_right hδR hR₀
  have hquad : δ * R ≤ δ * R ^ 2 := by
    have hh : R ≤ R ^ 2 := by nlinarith [mul_nonneg hR₀ (sub_nonneg.mpr hR)]
    exact mul_le_mul_of_nonneg_left hh hδ.le
  unfold tariff
  simp only [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  rw [show (Real.exp (-(R ^ 2) / 2 * ζ)) ^ 2 = Real.exp (2 * (-(R ^ 2) / 2 * ζ)) by
      rw [pow_two, ← Real.exp_add]; congr 1; ring,
    ← Real.exp_add, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  calc
    _ = -2 * δ * R ^ 2 + (ρ * R + 1 / 2) := by dsimp [δ]; ring
    _ ≤ -δ * R := by linarith

/-- On a source component of radius `ρ * observationScale t`, an upper bound
of order `t ^ (1 - η) * P` times a fixed power of the scale makes its discarded mass
negligible relative to `P` times any inverse power of that scale. -/
theorem farSource_mass_tendsto (σ : ℝ) (p : ℝ → DeterministicPolicy d)
    (S : ℝ → Set (Signal d)) (c : ℝ → Signal d) {ρ ζ η C : ℝ}
    (hgap : ρ ^ 2 + 2 * ζ + η < 1) (hC : 0 ≤ C) (k : ℕ)
    (hS : ∀ᶠ t in cheapLimit, MeasurableSet (S t))
    (hball : ∀ᶠ t in cheapLimit, ∀ᵐ x ∂(sourceLaw d σ).restrict (S t),
      (p t).sender x ∈ closedBall (c t) (ρ * observationScale t))
    (hcost : ∀ᶠ t in cheapLimit, sourceTracking σ (p t) (S t) ≤
      ENNReal.ofReal (C * (t ^ (1 - η) * rareMassScale σ t * observationScale t ^ k)))
    (j : ℕ) :
    Tendsto (fun t => observationScale t ^ j *
      (sourceLaw d σ).real (farSource σ (p t) (S t) (t ^ ζ)) / rareMassScale σ t)
      cheapLimit (𝓝 0) := by
  obtain ⟨δ, hδ, hf⟩ := tariff_div_floor_bound hgap
  have hdecay : Tendsto (fun R : ℝ =>
      (C / ballConstant d) * R ^ (k + j) * Real.exp (-δ * R)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(k + j) : ℝ) δ hδ
    simpa only [Real.rpow_natCast, mul_assoc, mul_zero] using h.const_mul (C / ballConstant d)

  have hp : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht1 => ⟨ht, ht1⟩⟩
  refine squeeze_zero' ?_ ?_ (hdecay.comp observationScale_tendsto)
  · filter_upwards [observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with t hR
    rw [← sourceMass_eq]
    exact div_nonneg (mul_nonneg (pow_nonneg hR.le _) measureReal_nonneg) (sourceMass_pos σ hR).le
  · filter_upwards [hp, observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
      observationScale_tendsto.eventually hf, hS, hball, hcost] with t ht hR hfloor hset hsupport htrack
    let R := observationScale t
    let P := rareMassScale σ t
    let L := Real.exp (-(ρ * R + 1) ^ 2 / 2)
    let A := t ^ ζ
    let M := (sourceLaw d σ).real (farSource σ (p t) (S t) A)
    have hP : 0 < P := by
      change 0 < rareMassScale σ t
      rw [← sourceMass_eq]
      exact sourceMass_pos σ hR
    have hL : 0 < L := Real.exp_pos _
    have hA : 0 < A := Real.rpow_pos_of_pos ht.1 _
    have hB := ballConstant_pos d
    have hD : 0 < ballConstant d * L * A ^ 2 := by positivity
    have hbudget : 0 ≤ C * (t ^ (1 - η) * P * R ^ k) :=
      mul_nonneg hC (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) hP.le) (pow_nonneg hR.le _))
    have hraw : ballConstant d * L * A ^ 2 * M ≤ C * (t ^ (1 - η) * P * R ^ k) :=
      (ENNReal.ofReal_le_ofReal_iff hbudget).mp
        ((farSource_mass_le_sourceTracking hset hsupport hA.le).trans htrack)
    have hM : M ≤ C * (t ^ (1 - η) * P * R ^ k) / (ballConstant d * L * A ^ 2) :=
      (le_div_iff₀ hD).2 (by simpa only [mul_comm M] using hraw)
    have ht' : tariff R = t := tariff_observationScale ht.1 ht.2.le
    have hratio : t ^ (1 - η) / (L * A ^ 2) ≤ Real.exp (-δ * R) := by
      change t ^ (1 - η) / (Real.exp (-(ρ * R + 1) ^ 2 / 2) * (t ^ ζ) ^ 2) ≤ _
      rw [← ht']
      exact hfloor
    change R ^ j * M / P ≤ (C / ballConstant d) * R ^ (k + j) * Real.exp (-δ * R)
    calc
      _ ≤ R ^ j * (C * (t ^ (1 - η) * P * R ^ k) / (ballConstant d * L * A ^ 2)) / P :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (pow_nonneg hR.le _)) hP.le
      _ = (C / ballConstant d) * R ^ (k + j) * (t ^ (1 - η) / (L * A ^ 2)) := by
        rw [pow_add]
        field_simp [hB.ne', hP.ne', hL.ne', hA.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)

/-- The manuscript's coarse budget `O(t * q * R²)` suffices when
`q / P` grows more slowly than every inverse positive power of `t`. -/
theorem farSource_mass_tendsto_of_coarse (σ : ℝ) (p : ℝ → DeterministicPolicy d)
    (S : ℝ → Set (Signal d)) (c : ℝ → Signal d) (q : ℝ → ℝ) {ρ ζ C : ℝ}
    (hgap : ρ ^ 2 + 2 * ζ < 1) (hC : 0 ≤ C)
    (hS : ∀ᶠ t in cheapLimit, MeasurableSet (S t))
    (hball : ∀ᶠ t in cheapLimit, ∀ᵐ x ∂(sourceLaw d σ).restrict (S t),
      (p t).sender x ∈ closedBall (c t) (ρ * observationScale t))
    (hq : ∀ η : ℝ, 0 < η → ∀ᶠ t in cheapLimit, q t ≤ rareMassScale σ t / t ^ η)
    (hcost : ∀ᶠ t in cheapLimit, sourceTracking σ (p t) (S t) ≤
      ENNReal.ofReal (C * (t * q t * observationScale t ^ 2)))
    (j : ℕ) :
    Tendsto (fun t => observationScale t ^ j *
      (sourceLaw d σ).real (farSource σ (p t) (S t) (t ^ ζ)) / rareMassScale σ t)
      cheapLimit (𝓝 0) := by
  let η := (1 - (ρ ^ 2 + 2 * ζ)) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  refine farSource_mass_tendsto σ p S c (η := η) (by dsimp [η]; linarith) hC 2 hS hball ?_ j
  have hp : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  filter_upwards [hp, hq η hη, hcost] with t ht hqt htrack
  refine htrack.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC))
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ t * (rareMassScale σ t / t ^ η) := mul_le_mul_of_nonneg_left hqt ht.le
    _ = t ^ (1 - η) * rareMassScale σ t := by
      rw [Real.rpow_sub ht, Real.rpow_one]
      ring

end

end Journal.Concentration
