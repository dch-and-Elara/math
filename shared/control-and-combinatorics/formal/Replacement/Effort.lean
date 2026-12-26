import Concentration.Policy
import Gaussian.TrimEffort

namespace Journal.Replacement

open Gaussian MeasureTheory Set Filter
open scoped BigOperators ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- The effort term retained in §5, under the original Gaussian source law. -/
def effortGain (σ t : ℝ) (u : Signal d → Signal d) (S : Set (Signal d)) : ℝ :=
  t * ∫ x in S, zeroGain (u x) x ∂sourceLaw d σ

theorem zeroGain_eq_inner (u x : Signal d) : zeroGain u x = 2 * ⟪x, u⟫ - ‖u‖ ^ 2 := by
  rw [zeroGain, norm_sub_sq_real, real_inner_comm]
  ring

/-- On the bounded source and sender region, the gain is Lipschitz in the
sender action up to the stated displacement. -/
theorem zeroGain_sub_le {x u c : Signal d} {B δ : ℝ}
    (hx : ‖x‖ ≤ B) (hu : ‖u‖ ≤ B) (hd : ‖u - c‖ ≤ δ) :
    |zeroGain u x - zeroGain c x| ≤ (4 * B + δ) * δ := by
  have h₀ : 0 ≤ δ := (norm_nonneg _).trans hd
  have h₁ : ‖u - x‖ ≤ 2 * B := (norm_sub_le u x).trans (by linarith)
  have h₂ : ‖c - x‖ ≤ 2 * B + δ := by
    calc
      ‖c - x‖ = ‖(c - u) + (u - x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖c - u‖ + ‖u - x‖ := norm_add_le _ _
      _ ≤ 2 * B + δ := by rw [norm_sub_rev c u]; linarith
  have h₃ : |‖c - x‖ - ‖u - x‖| ≤ δ := by
    refine (abs_norm_sub_norm_le (c - x) (u - x)).trans ?_
    rw [show c - x - (u - x) = c - u by abel, norm_sub_rev c u]
    exact hd
  rw [show zeroGain u x - zeroGain c x =
    (‖c - x‖ + ‖u - x‖) * (‖c - x‖ - ‖u - x‖) by unfold zeroGain; ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) h₃ (abs_nonneg _) (by linarith [norm_nonneg x])

private theorem zeroGain_sender_integrableOn (σ : ℝ) {u : Signal d → Signal d}
    (hu : Measurable u) {S : Set (Signal d)} (hS : MeasurableSet S) {B : ℝ}
    (hb : ∀ x ∈ S, ‖x‖ ≤ B ∧ ‖u x‖ ≤ B) :
    IntegrableOn (fun x => zeroGain (u x) x) S (sourceLaw d σ) := by
  have hmeas : Measurable (fun x => zeroGain (u x) x) := by unfold zeroGain; fun_prop
  apply Integrable.of_bound hmeas.aestronglyMeasurable (3 * B ^ 2)
  filter_upwards [ae_restrict_mem hS] with x hx
  obtain ⟨hx', hu'⟩ := hb x hx
  have hX := pow_le_pow_left₀ (norm_nonneg _) hx' 2
  have hU := pow_le_pow_left₀ (norm_nonneg _) hu' 2
  exact (zeroGain_bound _ _).trans (by linarith)

/-- Exact source-integral error bound. The replacement residual is bounded by
the source mass times the same coefficient for every component. -/
theorem effortGain_sub_le (σ : ℝ) (p : DeterministicPolicy d) {t B δ : ℝ} (ht : 0 ≤ t)
    {S : Set (Signal d)} (hS : MeasurableSet S) (c : Signal d)
    (hb : ∀ x ∈ S, ‖x‖ ≤ B ∧ ‖p.sender x‖ ≤ B ∧ ‖p.sender x - c‖ ≤ δ) :
    |effortGain σ t p.sender S - effortGain σ t (fun _ => c) S| ≤
      t * (4 * B + δ) * δ * (sourceLaw d σ).real S := by
  have hi := zeroGain_sender_integrableOn σ p.sender_measurable hS
    (fun x hx => ⟨(hb x hx).1, (hb x hx).2.1⟩)
  have hc := (zeroGain_integrable σ c).restrict (s := S)
  have h := norm_setIntegral_le_of_norm_le_const
    (f := fun x => zeroGain (p.sender x) x - zeroGain c x)
    (measure_lt_top (sourceLaw d σ) S) (fun x hx => by
      rw [Real.norm_eq_abs]
      obtain ⟨hX, hU, hD⟩ := hb x hx
      exact zeroGain_sub_le hX hU hD)
  unfold effortGain
  rw [← mul_sub, abs_mul, abs_of_nonneg ht, ← integral_sub hi hc]
  rw [Real.norm_eq_abs] at h
  calc
    _ ≤ t * ((4 * B + δ) * δ * (sourceLaw d σ).real S) := mul_le_mul_of_nonneg_left h ht
    _ = _ := by ring

/-- The preceding bound on the actual retained part of a component. -/
theorem effortGain_sub_mean_le (σ : ℝ) (p : DeterministicPolicy d) {t B δ : ℝ} (ht : 0 ≤ t)
    {S : Set (Signal d)} (hS : MeasurableSet S)
    (hb : ∀ x ∈ S \ Concentration.farSource σ p S δ, ‖x‖ ≤ B ∧ ‖p.sender x‖ ≤ B) :
    let T := S \ Concentration.farSource σ p S δ
    |effortGain σ t p.sender T -
      effortGain σ t (fun _ => Concentration.mean (Concentration.signalMeasure σ p S)) T| ≤
      t * (4 * B + δ) * δ * (sourceLaw d σ).real T := by
  exact effortGain_sub_le σ p ht (hS.diff (Concentration.farSource_measurable hS δ)) _
    (fun x hx => ⟨(hb x hx).1, (hb x hx).2, Concentration.retained_dist_le hx⟩)

/-- Sum of absolute errors. The right side contains total mass, even when
the index set depends on the cheap-control parameter. -/
theorem sum_abs_effortGain_sub_le {ι : Type*} (σ : ℝ) (p : DeterministicPolicy d)
    {t B δ : ℝ} (ht : 0 ≤ t) (I : Finset ι) (S : ι → Set (Signal d)) (c : ι → Signal d)
    (hS : ∀ i ∈ I, MeasurableSet (S i))
    (hb : ∀ i ∈ I, ∀ x ∈ S i, ‖x‖ ≤ B ∧ ‖p.sender x‖ ≤ B ∧ ‖p.sender x - c i‖ ≤ δ) :
    (∑ i ∈ I, |effortGain σ t p.sender (S i) - effortGain σ t (fun _ => c i) (S i)|) ≤
      t * (4 * B + δ) * δ * ∑ i ∈ I, (sourceLaw d σ).real (S i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => effortGain_sub_le σ p ht (hS i hi) (c i) (hb i hi)

theorem sum_effortGain_sub_le {ι : Type*} (σ : ℝ) (p : DeterministicPolicy d)
    {t B δ : ℝ} (ht : 0 ≤ t) (I : Finset ι) (S : ι → Set (Signal d)) (c : ι → Signal d)
    (hS : ∀ i ∈ I, MeasurableSet (S i))
    (hb : ∀ i ∈ I, ∀ x ∈ S i, ‖x‖ ≤ B ∧ ‖p.sender x‖ ≤ B ∧ ‖p.sender x - c i‖ ≤ δ) :
    |(∑ i ∈ I, effortGain σ t p.sender (S i)) - ∑ i ∈ I, effortGain σ t (fun _ => c i) (S i)| ≤
      t * (4 * B + δ) * δ * ∑ i ∈ I, (sourceLaw d σ).real (S i) := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_effortGain_sub_le σ p ht I S c hS hb)

end

end Journal.Replacement
