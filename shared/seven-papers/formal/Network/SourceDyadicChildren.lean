import Network.SourceDyadicEntropy
import Network.SourceFiniteConditioning
import Network.SourceQuantile

namespace Network.Source
open Set MeasureTheory ProbabilityTheory

noncomputable def childLabel (M : ℕ) [NeZero M] (x : ℝ) : Fin M :=
  if h : ⌊(M:ℝ)*x⌋₊ < M then ⟨_,h⟩ else 0

theorem childLabel_measurable (M : ℕ) [NeZero M] : Measurable (childLabel M) :=
  (measurable_of_countable (fun j : ℕ => if h : j < M then (⟨j,h⟩ : Fin M) else 0)).comp
    ((measurable_id.const_mul (M:ℝ)).nat_floor)

theorem childLabel_floor {M : ℕ} [NeZero M] {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    (childLabel M x : ℤ) = ⌊(M:ℝ)*x⌋ := by
  have hp : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have h := Nat.floor_lt (mul_nonneg hp.le hx.1) |>.mpr (by simpa using mul_lt_mul_of_pos_left hx.2 hp)
  unfold childLabel
  rw [dite_eq_left h]
  change (⌊(M:ℝ)*x⌋₊ : ℤ) = ⌊(M:ℝ)*x⌋
  rw [← Int.floor_toNat,Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hp.le hx.1))]

theorem childLabel_bounds {M : ℕ} [NeZero M] {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    (childLabel M x : ℝ) ≤ M*x ∧ M*x < (childLabel M x : ℝ)+1 := by
  have h := childLabel_floor (M := M) hx
  have h₁ := Int.floor_le ((M:ℝ)*x)
  have h₂ := Int.lt_floor_add_one ((M:ℝ)*x)
  rw [← h] at h₁ h₂
  exact ⟨by simpa using h₁,by simpa using h₂⟩

noncomputable def childDeviation {M : ℕ} (p : Fin M → ℝ) : ℝ := ∑ j, |p j-(M:ℝ)⁻¹|

/-- CDF control includes mass within a dyadic cell and atoms on cell boundaries. -/
theorem child_cdf_bound {ν : Measure ℝ} [IsProbabilityMeasure ν] (hs : ν (Ico (0:ℝ) 1)ᶜ = 0)
    {M : ℕ} [NeZero M] {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |cdf ν t-t| ≤ childDeviation (atomMass ν (childLabel M)) + (M:ℝ)⁻¹ := by
  classical
  let l := childLabel M
  let p := atomMass ν l
  let e := childDeviation p
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have he (U : Finset (Fin M)) : |∑ j ∈ U, p j - (U.card:ℝ)*(M:ℝ)⁻¹| ≤ e := by
    rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _))
  have hsum (U : Finset (Fin M)) : ∑ j ∈ U, p j = ν.real (l ⁻¹' ↑U) := by
    simp only [p,atomMass,← ENNReal.toReal_sum (fun _ _ => measure_ne_top ν _)]
    rw [sum_measure_preimage_singleton _ (fun j _ => (childLabel_measurable M) (measurableSet_singleton j))]
    rfl
  have hae : ∀ᵐ x ∂ν, x ∈ Ico (0:ℝ) 1 := mem_ae_iff.mpr hs
  rcases eq_or_lt_of_le ht.2 with h | h
  · have h₁ : ν (Iic 1) = 1 := by
      rw [← measure_univ (μ := ν)]
      exact measure_congr (hae.mono fun x hx => by simp [hx.2.le])
    have he' : 0 ≤ e := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simpa [h,cdf_eq_real,measureReal_def,h₁] using add_nonneg he' (inv_nonneg.mpr hM.le)
  · let k := l t
    have hk := childLabel_bounds (M := M) ⟨ht.1,h⟩
    have hlo : ν.real (l ⁻¹' ↑(Finset.Iio k)) ≤ cdf ν t := by
      rw [cdf_eq_real]
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [hae] with x hx hxl
      have hlt : l x < k := Finset.mem_Iio.mp hxl
      have hle : ((l x : ℕ):ℝ)+1 ≤ (k : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact le_of_mul_le_mul_left ((childLabel_bounds hx).2.le.trans (hle.trans hk.1)) hM
    have hhi : cdf ν t ≤ ν.real (l ⁻¹' ↑(Finset.Iic k)) := by
      rw [cdf_eq_real]
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [hae] with x hx hxt
      apply Finset.mem_Iic.mpr
      by_contra! hlt
      have hle : ((k : ℕ):ℝ)+1 ≤ (l x : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact (not_lt_of_ge (hle.trans ((childLabel_bounds hx).1.trans
        (mul_le_mul_of_nonneg_left hxt hM.le)))) hk.2
    rw [← hsum] at hlo hhi
    have h₁ := (abs_le.mp (he (Finset.Iio k))).1
    have h₂ := (abs_le.mp (he (Finset.Iic k))).2
    rw [Fin.card_Iio] at h₁
    rw [Fin.card_Iic,Nat.cast_add,Nat.cast_one] at h₂
    have hk₁ := mul_le_mul_of_nonneg_right hk.1 (inv_nonneg.mpr hM.le)
    have hk₂ := mul_le_mul_of_nonneg_right hk.2.le (inv_nonneg.mpr hM.le)
    rw [mul_comm (M:ℝ) t,mul_assoc, mul_inv_cancel₀ hM.ne',mul_one] at hk₁ hk₂
    exact abs_le.mpr ⟨by linarith [add_mul (k:ℝ) 1 (M:ℝ)⁻¹],by linarith [add_mul (k:ℝ) 1 (M:ℝ)⁻¹]⟩

#print axioms Network.Source.child_cdf_bound
end Network.Source
