import Gaussian.GaussianModel
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Journal.WindowSum

open Journal.Gaussian MeasureTheory Set
open scoped BigOperators

/-- Integrate a pointwise inequality over the active windows. Each local term
is counted once per window, and the common term is counted once on the union. -/
theorem sum_window_integrals_le {d : ℕ} {I : Type*} [Fintype I]
    (μ : Measure (Signal d)) (W : I → Set (Signal d))
    (L R : I → Signal d → ℝ) (C : Signal d → ℝ)
    (hW : ∀ i, MeasurableSet (W i))
    (hL : ∀ i, IntegrableOn (L i) (W i) μ)
    (hR : ∀ i, IntegrableOn (R i) (W i) μ)
    (hC : IntegrableOn C (⋃ i, W i) μ)
    (hpoint : ∀ y ∈ (⋃ i, W i), ∀ s : Finset I,
      (∀ i, i ∈ s ↔ y ∈ W i) → ∑ i ∈ s, L i y ≤ C y + ∑ i ∈ s, R i y) :
    (∑ i, ∫ y in W i, L i y ∂μ) ≤
      (∫ y in ⋃ i, W i, C y ∂μ) + ∑ i, ∫ y in W i, R i y ∂μ := by
  classical
  let U := ⋃ i, W i
  have hU : MeasurableSet U := MeasurableSet.iUnion hW
  have hCi : Integrable (U.indicator C) μ := (integrable_indicator_iff hU).mpr hC
  have hlocal (f : I → Signal d → ℝ) (hf : ∀ i, IntegrableOn (f i) (W i) μ) :
      ∀ i, Integrable ((W i).indicator (f i)) μ :=
    fun i => (integrable_indicator_iff (hW i)).mpr (hf i)
  have hLi := integrable_finsetSum Finset.univ (fun i _ => hlocal L hL i)
  have hRi := integrable_finsetSum Finset.univ (fun i _ => hlocal R hR i)
  have hpoint' (y : Signal d) :
      (∑ i, (W i).indicator (L i) y) ≤ U.indicator C y + ∑ i, (W i).indicator (R i) y := by
    by_cases hy : y ∈ U
    · let s := Finset.univ.filter (fun i => y ∈ W i)
      have hs (i : I) : i ∈ s ↔ y ∈ W i := by simp [s]
      have hsum (f : I → Signal d → ℝ) :
          (∑ i, (W i).indicator (f i) y) = ∑ i ∈ s, f i y := by
        simp only [s, Finset.sum_filter, indicator_apply]
      rw [hsum L, hsum R, indicator_of_mem hy]
      exact hpoint y hy s hs
    · have hnot (i : I) : y ∉ W i := fun hi => hy (mem_iUnion.mpr ⟨i, hi⟩)
      simp [hy, hnot]
  have hsumIntegral (f : I → Signal d → ℝ) (hf : ∀ i, IntegrableOn (f i) (W i) μ) :
      (∫ y, ∑ i, (W i).indicator (f i) y ∂μ) = ∑ i, ∫ y in W i, f i y ∂μ := by
    rw [integral_finsetSum Finset.univ (fun i _ => hlocal f hf i)]
    exact Finset.sum_congr rfl (fun i _ => integral_indicator (hW i))
  have hint := integral_mono hLi (hCi.add hRi) hpoint'
  rw [integral_add' hCi hRi, hsumIntegral L hL, hsumIntegral R hR, integral_indicator hU] at hint
  exact hint

/-- Any two windows containing the same point lie in the same sector when
windows from distinct sectors are disjoint. -/
theorem sector_eq_of_mem_active {d : ℕ} {I S : Type*}
    (W : I → Set (Signal d)) (sector : I → S)
    (hdisj : ∀ ⦃i j⦄, sector i ≠ sector j → Disjoint (W i) (W j))
    {y : Signal d} {s : Finset I} (hs : ∀ i, i ∈ s ↔ y ∈ W i)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    sector i = sector j := by
  by_contra hne
  exact Set.disjoint_left.mp (hdisj hne) ((hs i).mp hi) ((hs j).mp hj)

end Journal.WindowSum