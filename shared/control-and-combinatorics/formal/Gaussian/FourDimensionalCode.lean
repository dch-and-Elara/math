
import Gaussian.SphericalCode

namespace Journal.Gaussian

open WithLp

private abbrev RootIndex := Fin 6 × Fin 2 × Fin 2

/-- The six coordinate planes, with the first index smaller than the second. -/
private def rootPlane (i : Fin 6) : Fin 4 × Fin 4 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | _ => (2, 3)

private def signedCoordinate (s : Fin 2) : ℤ := if s = 0 then 1 else -1

private def rootCoord (v : RootIndex) (k : Fin 4) : ℤ :=
  let p := rootPlane v.1
  if k = p.1 then signedCoordinate v.2.1
  else if k = p.2 then signedCoordinate v.2.2 else 0

private theorem rootCoord_norm :
    ∀ v : RootIndex, ∑ k : Fin 4, rootCoord v k ^ 2 = 2 := by
  decide

private theorem rootCoord_separation :
    ∀ v w : RootIndex, v ≠ w → 2 ≤ ∑ k : Fin 4, (rootCoord v k - rootCoord w k) ^ 2 := by
  decide

private noncomputable def rootVector (v : RootIndex) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 (fun k => (rootCoord v k : ℝ) / Real.sqrt 2)

private theorem rootVector_mem_sphere (v : RootIndex) :
    rootVector v ∈ Metric.sphere 0 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq := EuclideanSpace.real_norm_sq_eq (rootVector v)
  have hsum : ∑ k : Fin 4, ((rootCoord v k : ℝ) ^ 2) = 2 := by
    exact_mod_cast rootCoord_norm v
  change ‖rootVector v‖ ^ 2 =
    ∑ k : Fin 4, ((rootCoord v k : ℝ) / Real.sqrt 2) ^ 2 at hsq
  simp_rw [div_pow] at hsq
  rw [← Finset.sum_div, hsum, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  nlinarith [norm_nonneg (rootVector v)]

private theorem rootVector_separation (v w : RootIndex) (hvw : v ≠ w) :
    1 ≤ dist (rootVector v) (rootVector w) := by
  rw [dist_eq_norm]
  have hsq := EuclideanSpace.real_norm_sq_eq (rootVector v - rootVector w)
  change ‖rootVector v - rootVector w‖ ^ 2 =
    ∑ k : Fin 4, ((rootCoord v k : ℝ) / Real.sqrt 2 -
      (rootCoord w k : ℝ) / Real.sqrt 2) ^ 2 at hsq
  have hsum : 2 ≤ ∑ k : Fin 4, ((rootCoord v k : ℝ) - (rootCoord w k : ℝ)) ^ 2 := by
    exact_mod_cast rootCoord_separation v w hvw
  simp_rw [← sub_div, div_pow] at hsq
  rw [← Finset.sum_div, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  nlinarith [norm_nonneg (rootVector v - rootVector w)]

/-- The 24 D₄ roots, normalized, attain chord distance at least one.
The finite checks concern integer squared lengths and use kernel reduction. -/
theorem four_dimensional_closedCode_twenty_four :
    ∃ code : Fin 24 → EuclideanSpace ℝ (Fin 4),
      ClosedCode (Metric.sphere 0 1) 1 code := by
  let e : RootIndex ≃ Fin 24 := Fintype.equivFinOfCardEq (by simp [RootIndex])
  refine ⟨fun i => rootVector (e.symm i), fun i => rootVector_mem_sphere _, ?_⟩
  intro i j hij
  exact rootVector_separation _ _ (fun h => hij (e.symm.injective h))

/-- The four-dimensional code step, with just Musin's geometric upper input. -/
theorem four_dimensional_code_stability_of_no_twenty_five
    (h25 : ¬ ∃ code : Fin 25 → EuclideanSpace ℝ (Fin 4),
      ClosedCode (Metric.sphere 0 1) 1 code) :
    ∃ σ₀ > (1 : ℝ) / 2, ∀ σ > σ₀,
      (∃ code : Fin 24 → EuclideanSpace ℝ (Fin 4),
        ClosedCode (Metric.sphere 0 1) (2 / signalRadius σ) code) ∧
      (¬ ∃ code : Fin 25 → EuclideanSpace ℝ (Fin 4),
        ClosedCode (Metric.sphere 0 1) (2 / signalRadius σ) code) :=
  four_dimensional_code_stability four_dimensional_closedCode_twenty_four h25

#print axioms four_dimensional_closedCode_twenty_four
#print axioms four_dimensional_code_stability_of_no_twenty_five

end Journal.Gaussian
