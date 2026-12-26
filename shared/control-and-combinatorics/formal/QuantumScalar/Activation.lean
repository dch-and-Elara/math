import Gaussian.ProjectedSource
import Threshold.Effort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Journal.QuantumScalar

open Journal.Gaussian Journal.Gaussian.Threshold
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators NNReal

noncomputable section

/-- A virtual source subdensity in the longitudinal variable
s = R (x / σ - U₀). -/
structure DensityBound (σ R : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∀ᵐ s ∂volume, 0 ≤ f s ∧ f s ≤ sourceDensity σ R s

def activeDensity (σ R : ℝ) (a : ℝ → ℝ) (s : ℝ) : ℝ :=
  sourceDensity σ R s * a s

def binnedActivation {ι : Type*} [Fintype ι] (B : ι → Set ℝ)
    (a : ι → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ i, (B i).indicator (a i) s

theorem binnedActivation_valid {ι : Type*} [Fintype ι] (B : ι → Set ℝ) (a : ι → ℝ → ℝ)
    (hB : ∀ i, MeasurableSet (B i)) (hdis : Pairwise fun i j => Disjoint (B i) (B j))
    (ha : ∀ i, Measurable (a i)) (hprob : ∀ i s, a i s ∈ Icc 0 1) :
    Measurable (binnedActivation B a) ∧ ∀ s, binnedActivation B a s ∈ Icc 0 1 := by
  classical
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => (ha i).indicator (hB i)), ?_⟩
  intro s
  unfold binnedActivation
  by_cases hs : ∃ i, s ∈ B i
  · obtain ⟨i, hi⟩ := hs
    rw [Finset.sum_eq_single i, indicator_of_mem hi]
    · exact hprob i s
    · intro j _ hj
      exact indicator_of_notMem (fun h => Set.disjoint_left.mp (hdis hj) h hi) _
    · simp
  · have hzero (i : ι) : (B i).indicator (a i) s = 0 :=
      indicator_of_notMem (fun h => hs ⟨i, h⟩) _
    simp [hzero]

private theorem phi_continuous : Continuous phi := by
  rw [show phi = fun s => phi 0 * Real.exp (-s ^ 2 / 2) from funext phi_eq]
  fun_prop

theorem sourceDensity_measurable (σ R : ℝ) : Measurable (sourceDensity σ R) := by
  have hφ := phi_continuous.measurable
  unfold sourceDensity
  fun_prop

theorem sourceDensity_nonneg (σ R s : ℝ) : 0 ≤ sourceDensity σ R s :=
  div_nonneg (phi_pos _).le (phi_pos _).le

theorem activeDensity_bound {σ R : ℝ} {a : ℝ → ℝ}
    (ha : Measurable a) (hprob : ∀ s, a s ∈ Icc 0 1) :
    DensityBound σ R (activeDensity σ R a) := by
  refine ⟨(sourceDensity_measurable σ R).mul ha, ae_of_all _ fun s => ?_⟩
  refine ⟨mul_nonneg (sourceDensity_nonneg σ R s) (hprob s).1, ?_⟩
  exact mul_le_of_le_one_right (sourceDensity_nonneg σ R s) (hprob s).2

theorem binnedDensity_bound {ι : Type*} [Fintype ι] (σ R : ℝ) (B : ι → Set ℝ)
    (a : ι → ℝ → ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hdis : Pairwise fun i j => Disjoint (B i) (B j))
    (ha : ∀ i, Measurable (a i)) (hprob : ∀ i s, a i s ∈ Icc 0 1) :
    DensityBound σ R (activeDensity σ R (binnedActivation B a)) := by
  obtain ⟨hmeas, hunit⟩ := binnedActivation_valid B a hB hdis ha hprob
  exact activeDensity_bound hmeas hunit

theorem sourceDensity_integrable {σ R : ℝ} (hR : 0 < R) : Integrable (sourceDensity σ R) := by
  unfold sourceDensity
  exact (((integrable_gaussianPDFReal 0 1).comp_add_left _).comp_div hR.ne').div_const _

theorem sourceDensity_first_integrable {σ R : ℝ} (hR : 0 < R) :
    Integrable (fun s => s * sourceDensity σ R s) := by
  let U := sourceLevel σ R
  let G := fun x : ℝ => R * (x - U)
  have hi : Integrable G (gaussianReal 0 1) := (IsGaussian.integrable_id.sub (integrable_const U)).const_mul R
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hi
  simp only [toReal_gaussianPDF] at hi
  have hh := ((hi.comp_add_left U).comp_div hR.ne').div_const (phi U)
  have he (s : ℝ) : G (U + s / R) = s := by
    simp [G, mul_div_cancel₀ _ hR.ne']
  simpa only [sourceDensity, he, mul_div_assoc] using hh

theorem DensityBound.integrable {σ R : ℝ} {f : ℝ → ℝ}
    (h : DensityBound σ R f) (hR : 0 < R) : Integrable f := by
  refine (sourceDensity_integrable (σ := σ) hR).mono' h.measurable.aestronglyMeasurable ?_
  exact h.bounded.mono fun s hs => by simpa only [Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2

theorem DensityBound.first_integrable {σ R : ℝ} {f : ℝ → ℝ}
    (h : DensityBound σ R f) (hR : 0 < R) : Integrable (fun s => s * f s) := by
  refine (sourceDensity_first_integrable (σ := σ) hR).norm.mono'
    (measurable_id.mul h.measurable).aestronglyMeasurable ?_
  filter_upwards [h.bounded] with s hs
  rw [norm_mul, norm_mul, Real.norm_eq_abs (f s), Real.norm_eq_abs (sourceDensity σ R s),
    abs_of_nonneg hs.1, abs_of_nonneg (sourceDensity_nonneg σ R s)]
  exact mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)

/-- The actual scalar Gaussian source integral in the normalized coordinate.
The source mass scale is the full Jacobian and density prefactor. -/
theorem gaussian_source_change (σ : ℝ) {R : ℝ} (hR : 0 < R) (g : ℝ → ℝ) :
    (∫ x, g (R * (x - sourceLevel σ R)) ∂gaussianReal 0 1) =
      sourceMass σ R * ∫ s, g s * sourceDensity σ R s := by
  let U := sourceLevel σ R
  let F := fun x : ℝ => phi x * g (R * (x - U))
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul]
  change (∫ x, F x) = _
  have he := Measure.integral_comp_div (fun x => F (U + x)) R
  rw [integral_add_left_eq_self, abs_of_pos hR, smul_eq_mul] at he
  have hf (s : ℝ) : F (U + s / R) = phi U * (g s * sourceDensity σ R s) := by
    unfold F
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hR.ne']
    change phi (U + s / R) * g s = phi U * (g s * (phi (U + s / R) / phi U))
    rw [mul_left_comm (phi U) (g s), ← mul_div_assoc, mul_div_cancel_left₀ _ (phi_pos U).ne', mul_comm]
  calc
    _ = (∫ s, F (U + s / R)) / R := (eq_div_iff hR.ne').mpr (by simpa only [mul_comm] using he.symm)
    _ = _ := by
      simp_rw [hf, integral_const_mul]
      unfold sourceMass
      ring

/-- Activating on a measurable event gives its zero-one Gaussian subdensity. -/
theorem eventDensity_bound (σ R : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    DensityBound σ R (activeDensity σ R (S.indicator (fun _ => (1 : ℝ)))) := by
  apply activeDensity_bound (measurable_const.indicator hS)
  intro s
  by_cases hs : s ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, hs]

/-- Any subcollection of finitely many measurable source bins can be active. -/
theorem binUnionDensity_bound {ι : Type*} (σ R : ℝ) (J : Finset ι) (B : ι → Set ℝ)
    (hB : ∀ i ∈ J, MeasurableSet (B i)) :
    DensityBound σ R (activeDensity σ R ((⋃ i ∈ J, B i).indicator (fun _ => (1 : ℝ)))) :=
  eventDensity_bound σ R (MeasurableSet.biUnion (Finset.countable_toSet J) hB)
#print axioms binnedDensity_bound
#print axioms gaussian_source_change
#print axioms binUnionDensity_bound

end
end Journal.QuantumScalar
