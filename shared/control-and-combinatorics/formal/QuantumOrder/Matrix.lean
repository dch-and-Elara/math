import QuantumOrder.Increments
import Testing.MatrixTrace
import Testing.Clipping

namespace Journal.QuantumOrder
open Matrix Journal.Shorting Journal.KernelBound Journal.Testing
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

private theorem cfc_sq_sub (F : Mat n) (hF : F.IsHermitian) (r H : ℝ) :
    cfc (fun v : ℝ => r * (v-H)^2) F = r • ((F-H • 1)*(F-H • 1)) := by
  have h : cfc (fun v : ℝ => v-H) F = F - H • 1 := by
    rw [cfc_sub (fun v => v) (fun _ => H) F (F.finite_real_spectrum.continuousOn _)
      (F.finite_real_spectrum.continuousOn _), cfc_id' ℝ F hF.isSelfAdjoint,
      cfc_const H F hF.isSelfAdjoint,Algebra.algebraMap_eq_smul_one]
  simp only [pow_two]
  rw [cfc_const_mul r _ F (F.finite_real_spectrum.continuousOn _),
    cfc_mul (fun v => v-H) (fun v => v-H) F (F.finite_real_spectrum.continuousOn _)
      (F.finite_real_spectrum.continuousOn _),h]

/-- Ordered finite increments give the common scalar lower bound at every
observation. No commutation between receiver, reference, and rows is used. -/
theorem matrix_cost (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (H : ℝ) (T : Mat n) (hT : T.PosSemidef) (B : ι → Mat n)
    (hB : ∀ i, (B i).PosSemidef) (hle : ∀ i, B i ≼ T)
    (F : Mat n) (hF : F.IsHermitian) :
    ∑ i, (B i).trace.re * step p (charge x y H) i ≤
      x * tracePair T (F*F) + y * tracePair (weightedRows p B) ((F-H • 1)*(F-H • 1)) := by
  let a i := step p (charge x y H) i
  let L := (F - H • 1) * (F - H • 1)
  let f i (v : ℝ) := max (a i - p i*y*(v-H)^2) 0
  have hd (i : ι) : (cfc (f i) F).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    apply cfc_nonneg
    intro v _
    exact le_max_right _ _
  have hi (i : ι) : a i • (1 : Mat n) - (p i*y) • L ≼ cfc (f i) F := by
    apply Matrix.le_iff.mp
    have he : cfc (fun v : ℝ => a i - p i*y*(v-H)^2) F =
        a i • (1 : Mat n) - (p i*y) • L := by
      rw [cfc_sub (fun _ => a i) (fun v => p i*y*(v-H)^2) F
        (F.finite_real_spectrum.continuousOn _) (F.finite_real_spectrum.continuousOn _),
        cfc_const _ F hF.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,cfc_sq_sub F hF]
    rw [← he]
    exact cfc_mono (fun _ _ => le_max_left _ _) (F.finite_real_spectrum.continuousOn _)
      (F.finite_real_spectrum.continuousOn _)
  have hsum : (∑ i, cfc (f i) F) ≼ x • (F * F) := by
    apply Matrix.le_iff.mp
    have he : cfc (fun v : ℝ => x * v^2) F = x • (F*F) := by
      simpa using cfc_sq_sub F hF x 0
    rw [← cfc_sum f F _ (fun _ _ => F.finite_real_spectrum.continuousOn _),← he]
    apply cfc_mono _ (F.finite_real_spectrum.continuousOn _) (F.finite_real_spectrum.continuousOn _)
    intro v _
    rw [Finset.sum_apply]
    exact deficit_le p hp hx hy H v
  have hr := tracePair_mono_right hT hsum
  rw [tracePair_sum_right,tracePair_smul_right] at hr
  rw [← sub_le_iff_le_add, weightedRows,tracePair_sum_left, Finset.mul_sum,← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) hr
  refine le_trans ?_ (tracePair_mono_left (hle i) (hd i))
  have h := tracePair_mono_right (hB i) (hi i)
  rw [tracePair_sub_right, tracePair_smul_right,tracePair_smul_right] at h
  rw [tracePair_smul_left]
  simp only [tracePair, mul_one, L, a] at h ⊢
  linarith only [h]

#print axioms matrix_cost
end
end Journal.QuantumOrder
