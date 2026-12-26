import Threshold.Crossover

namespace Journal.Gaussian.Threshold

open MeasureTheory Set

/-- Completing the two squared losses gives the harmonic overlap penalty. -/
theorem twoQuadraticLosses_ge {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h v : ℝ) :
    h ^ 2 * overlapFactor A B ≤ A * v ^ 2 + B * (h - v) ^ 2 := by
  by_cases he : A + B = 0
  · have ha : A = 0 := by linarith
    have hb : B = 0 := by linarith
    simp [ha, hb, overlapFactor]
  · have hp : 0 < A + B := lt_of_le_of_ne (add_nonneg hA hB) (fun h => he h.symm)
    unfold overlapFactor
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith only [sq_nonneg ((A + B) * v - B * h)]

noncomputable def physicalOverlap (σ R m z y : ℝ) : ℝ :=
  overlapFactor (phi y) (m * sourceMass σ R * phi (y - height σ R z))

theorem gaussianOverlap_changeCoordinates {σ R m z : ℝ} (hR : 0 < R) (hm : 0 ≤ m) (x : ℝ) :
    gaussianOverlap σ R m z x = (R / (tariff R * sourceMass σ R)) *
      physicalOverlap σ R m z (observationLevel σ R + x / R) := by
  rcases hm.eq_or_lt with he | hmpos
  · subst m
    simp [gaussianOverlap, physicalOverlap, rareDensity, overlapFactor]
  unfold gaussianOverlap physicalOverlap
  have hP : 0 < sourceMass σ R := div_pos (phi_pos _) hR
  have ht : 0 < tariff R := Real.exp_pos _
  have hl := div_pos hR (mul_pos ht hP)
  rw [← overlap_homogeneous hl (phi_pos _) (mul_pos (mul_pos hmpos hP) (phi_pos _))]
  unfold centralDensity rareDensity
  congr 1 <;> field_simp [ht.ne', hP.ne']

theorem windowOverlap_physical {σ ε R m z : ℝ} (hε : 0 ≤ ε) (hR : 0 < R) (hm : 0 ≤ m) :
    windowOverlap σ ε R m z = R ^ 2 / (tariff R * sourceMass σ R) *
      (∫ y in Icc (observationLevel σ R - ε * R) (observationLevel σ R + ε * R),
        physicalOverlap σ R m z y) := by
  let Y := observationLevel σ R
  let f := physicalOverlap σ R m z
  have hi : -(ε * R ^ 2) ≤ ε * R ^ 2 := by nlinarith [mul_nonneg hε (sq_nonneg R)]
  have hj : Y - ε * R ≤ Y + ε * R := by nlinarith [mul_nonneg hε hR.le]
  rw [windowOverlap, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hi]
  simp_rw [gaussianOverlap_changeCoordinates hR hm, intervalIntegral.integral_const_mul]
  change R / (tariff R * sourceMass σ R) * (∫ x in -(ε * R ^ 2)..ε * R ^ 2, f (Y + x / R)) = _
  simp_rw [add_comm Y (_ / R)]
  rw [intervalIntegral.integral_comp_div_add f hR.ne' Y, smul_eq_mul,
    show -(ε * R ^ 2) / R + Y = Y - ε * R by field_simp; ring,
    show ε * R ^ 2 / R + Y = Y + ε * R by field_simp; ring,
    intervalIntegral.integral_of_le hj, integral_Icc_eq_integral_Ioc]
  ring

/-- A scalar receiver's window risk dominates the exact Gaussian overlap in the
normalization used by the uniform comparison. -/
theorem physical_window_loss_lower {σ ε R m z : ℝ} (hε : 0 ≤ ε) (hR : 0 < R) (hm : 0 ≤ m)
    (v : ℝ → ℝ) (h : ℝ)
    (hv : IntegrableOn (fun y => phi y * v y ^ 2 +
       (m * sourceMass σ R * phi (y - height σ R z)) * (h - v y) ^ 2)
       (Icc (observationLevel σ R - ε * R) (observationLevel σ R + ε * R))) :
    (h / R) ^ 2 * windowOverlap σ ε R m z ≤
      (∫ y in Icc (observationLevel σ R - ε * R) (observationLevel σ R + ε * R),
         phi y * v y ^ 2 + (m * sourceMass σ R * phi (y - height σ R z)) * (h - v y) ^ 2) /
        (tariff R * sourceMass σ R) := by
  let f := physicalOverlap σ R m z
  have hP : 0 < sourceMass σ R := div_pos (phi_pos _) hR
  have ht : 0 < tariff R := Real.exp_pos _
  have hf : Continuous f := by
    change Continuous (fun y => overlapFactor (phi y) (m * sourceMass σ R * phi (y - height σ R z)))
    have hφ : Continuous phi := by
      have he : phi = fun y => phi 0 * Real.exp (-y ^ 2 / 2) := funext phi_eq
      rw [he]; fun_prop
    refine continuous_overlap hφ (continuous_const.mul (hφ.comp (continuous_id.sub continuous_const))) ?_
    intro y
    exact add_pos_of_pos_of_nonneg (phi_pos _) (mul_nonneg (mul_nonneg hm hP.le) (phi_pos _).le)
  have hle := setIntegral_mono_on (hf.const_mul (h ^ 2)).integrableOn_Icc hv measurableSet_Icc
    (fun y _ => twoQuadraticLosses_ge (phi_pos y).le
      (mul_nonneg (mul_nonneg hm hP.le) (phi_pos _).le) h (v y))
  rw [integral_const_mul] at hle
  rw [windowOverlap_physical hε hR hm]
  apply (le_div_iff₀ (mul_pos ht hP)).mpr
  convert hle using 1
  field_simp [ht.ne', hP.ne']
  rfl

end Journal.Gaussian.Threshold
