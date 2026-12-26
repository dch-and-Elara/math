import Testing.Moments

namespace Journal.Testing

open Matrix Journal.Shorting
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

def clipScalar (H x : ℝ) : ℝ := min H (max 0 x)

private theorem clipScalar_sq {H : ℝ} (hH : 0 ≤ H) (x : ℝ) :
    clipScalar H x ^ 2 ≤ x ^ 2 ∧ (clipScalar H x - H) ^ 2 ≤ (x - H) ^ 2 := by
  by_cases hx : x ≤ 0
  · rw [clipScalar, max_eq_left hx, min_eq_right hH]
    constructor <;> nlinarith [sq_nonneg x, mul_nonneg hH (neg_nonneg.mpr hx)]
  · have hx' : 0 ≤ x := le_of_lt (lt_of_not_ge hx)
    rw [clipScalar, max_eq_right hx']
    by_cases hxH : x ≤ H
    · simp [min_eq_right hxH]
    · rw [min_eq_left (le_of_lt (lt_of_not_ge hxH))]
      exact ⟨(sq_le_sq₀ hH hx').2 (le_of_lt (lt_of_not_ge hxH)), by simpa using sq_nonneg (x - H)⟩

/-- Spectral clipping of a Hermitian observable to the interval [0,H]. -/
noncomputable def clipObservable (H : ℝ) (Z : Mat n) : Mat n :=
  cfc (clipScalar H) Z

theorem clipObservable_isHermitian (H : ℝ) (Z : Mat n) : (clipObservable H Z).IsHermitian :=
  cfc_predicate (clipScalar H) Z

private theorem cfc_real_mul (Z : Mat n) (f g : ℝ → ℝ) :
    cfc (fun x => f x * g x) Z = cfc f Z * cfc g Z :=
  cfc_mul f g Z (Z.finite_real_spectrum.continuousOn _) (Z.finite_real_spectrum.continuousOn _)

private theorem cfc_real_sub (Z : Mat n) (f g : ℝ → ℝ) :
    cfc (fun x => f x - g x) Z = cfc f Z - cfc g Z :=
  cfc_sub f g Z (Z.finite_real_spectrum.continuousOn _) (Z.finite_real_spectrum.continuousOn _)

private theorem clipObservable_sq_full (Z : Mat n) (hZ : Z.IsHermitian) {H : ℝ} (hH : 0 ≤ H) :
    clipObservable H Z * clipObservable H Z ≼ Z * Z ∧
    (clipObservable H Z - H • 1) * (clipObservable H Z - H • 1) ≼
      (Z - H • 1) * (Z - H • 1) := by
  have hcst : cfc (fun _ : ℝ => H) Z = H • (1 : Mat n) := by
    rw [cfc_const H Z hZ.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have hid : cfc (fun x : ℝ => x) Z = Z := cfc_id' ℝ Z hZ.isSelfAdjoint
  have hc1 : cfc (fun x => clipScalar H x - H) Z = clipObservable H Z - H • 1 := by
    rw [cfc_real_sub Z (clipScalar H) (fun _ => H), hcst]
    rfl
  have hc2 : cfc (fun x : ℝ => x - H) Z = Z - H • 1 := by
    rw [cfc_real_sub Z (fun x => x) (fun _ => H), hid, hcst]
  constructor
  · apply Matrix.le_iff.mp
    have hl := cfc_real_mul Z (clipScalar H) (clipScalar H)
    have hr := cfc_real_mul Z (fun x => x) (fun x => x)
    rw [hid] at hr
    rw [clipObservable, ← hl, ← hr]
    exact cfc_mono (fun x _ => by simpa only [pow_two] using (clipScalar_sq hH x).1)
      (Z.finite_real_spectrum.continuousOn _) (Z.finite_real_spectrum.continuousOn _)
  · apply Matrix.le_iff.mp
    rw [← hc1, ← hc2, ← cfc_real_mul, ← cfc_real_mul]
    exact cfc_mono (fun x _ => by simpa only [pow_two] using (clipScalar_sq hH x).2)
      (Z.finite_real_spectrum.continuousOn _) (Z.finite_real_spectrum.continuousOn _)

private theorem clip_fixed_left {Z P : Mat n} (hZ : Z.IsHermitian) (hPZ : P * Z = Z)
    {H : ℝ} (hH : 0 ≤ H) : P * clipObservable H Z = clipObservable H Z := by
  let f (x : ℝ) := clipScalar H x / x
  have h := cfc_real_mul Z (fun x => x) f
  have hfun : (fun x => x * f x) = clipScalar H := by
    funext x
    by_cases hx : x = 0
    · simp [hx, clipScalar, hH]
    · exact mul_div_cancel₀ _ hx
  rw [hfun, cfc_id' ℝ Z hZ.isSelfAdjoint] at h
  unfold clipObservable
  rw [h, ← mul_assoc, hPZ]

private theorem shifted_square_compression {W P : Mat n}
    (hPW : P * W = W) (hWP : W * P = W) (H : ℝ) :
    compress P ((W - H • 1) * (W - H • 1)) = (W - H • P) * (W - H • P) := by
  have hl : P * (W - H • 1) = W - H • P := by
    rw [Matrix.mul_sub, Matrix.mul_smul, mul_one, hPW]
  have hr : (W - H • 1) * P = W - H • P := by
    rw [Matrix.sub_mul, Matrix.smul_mul, one_mul, hWP]
  unfold compress
  rw [← mul_assoc, mul_assoc (P * (W - H • 1)), hl, hr]

/-- On the cell support, clipping reduces both the central square and the
height-centred rare square used in §7.4. -/
theorem clip_reduces_cell_squares {Z P : Mat n} (hZ : Z.IsHermitian) (hP : P.IsHermitian)
    (hPZ : P * Z = Z) {H : ℝ} (hH : 0 ≤ H) :
    let V := clipObservable H Z
    V.IsHermitian ∧ P * V = V ∧
      V * V ≼ Z * Z ∧ (V - H • P) * (V - H • P) ≼ (Z - H • P) * (Z - H • P) := by
  let V := clipObservable H Z
  have hV : V.IsHermitian := clipObservable_isHermitian H Z
  have hPV : P * V = V := clip_fixed_left hZ hPZ hH
  have hVP : V * P = V := by
    simpa only [conjTranspose_mul, hV.eq, hP.eq] using congrArg Matrix.conjTranspose hPV
  have hZP : Z * P = Z := by
    simpa only [conjTranspose_mul, hZ.eq, hP.eq] using congrArg Matrix.conjTranspose hPZ
  obtain ⟨h₀, h₁⟩ := clipObservable_sq_full Z hZ hH
  refine ⟨hV, hPV, h₀, ?_⟩
  have h : ((Z - H • 1) * (Z - H • 1) - (V - H • 1) * (V - H • 1)).PosSemidef := h₁
  have hs := h.conjTranspose_mul_mul_same P
  rw [hP.eq, Matrix.mul_sub, Matrix.sub_mul] at hs
  change (compress P ((Z - H • 1) * (Z - H • 1)) -
    compress P ((V - H • 1) * (V - H • 1))).PosSemidef at hs
  rw [shifted_square_compression hPZ hZP H, shifted_square_compression hPV hVP H] at hs
  exact hs

#print axioms clip_reduces_cell_squares

end Journal.Testing
