
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Tactic.Linarith

namespace Journal.Gaussian

open scoped TensorProduct InnerProductSpace
open Set UniformSpace

/-- Uniform continuity of a vector-state expectation over all contractions. -/
theorem vectorExpectation_distance {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖⟪v, T v⟫_ℂ - ⟪w, T w⟫_ℂ‖ ≤ 2 * ‖v - w‖ := by
  have hnorm (x : H) : ‖T x‖ ≤ ‖x‖ :=
    (T.le_opNorm x).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (norm_nonneg x)])
  have heq :
      ⟪v, T v⟫_ℂ - ⟪w, T w⟫_ℂ = ⟪v - w, T v⟫_ℂ + ⟪w, T (v - w)⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right, map_sub]
    ring
  rw [heq]
  calc
    _ ≤ ‖⟪v - w, T v⟫_ℂ‖ + ‖⟪w, T (v - w)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖v - w‖ * ‖T v‖ + ‖w‖ * ‖T (v - w)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ _ := by
      rw [hw, one_mul, two_mul]
      exact add_le_add ((mul_le_mul_of_nonneg_left (hnorm v) (norm_nonneg _)).trans_eq
        (by rw [hv, mul_one])) (hnorm _)

private theorem normalize_near_unit {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {v w : H} (hv : ‖v‖ = 1) (hw : 0 < ‖w‖) :
    ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 ∧ ‖v - (‖w‖⁻¹ : ℝ) • w‖ ≤ 2 * ‖v - w‖ := by
  have hinv : 0 ≤ ‖w‖⁻¹ := inv_nonneg.mpr hw.le
  have hnormalize : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hinv, inv_mul_cancel₀ hw.ne']
  have hnormDiff : ‖w - (‖w‖⁻¹ : ℝ) • w‖ = |‖w‖ - 1| := by
    rw [show w - (‖w‖⁻¹ : ℝ) • w = (1 - ‖w‖⁻¹ : ℝ) • w by
      rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs,
      ← abs_of_nonneg (a := ‖w‖) hw.le, ← abs_mul, abs_of_nonneg hw.le,
      sub_mul, one_mul, inv_mul_cancel₀ hw.ne']
  have habs : |‖w‖ - 1| ≤ ‖v - w‖ := by
    rw [← hv, ← abs_neg, neg_sub]
    exact abs_norm_sub_norm_le v w
  refine ⟨hnormalize, ?_⟩
  calc
    _ ≤ ‖v - w‖ + ‖w - (‖w‖⁻¹ : ℝ) • w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [hnormDiff, two_mul]; exact add_le_add le_rfl habs

/-- A vector in the completed complex tensor product can be approximated by
unit vectors supported on finite-dimensional local factors. -/
theorem unitVector_finite_local_support_approx
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ψ : Completion (H ⊗[ℂ] K)) (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Submodule ℂ H) (F : Submodule ℂ K),
      Module.Finite ℂ E ∧ Module.Finite ℂ F ∧
        ∃ φ : E ⊗[ℂ] F, ‖φ‖ = 1 ∧
          ‖ψ - ((TensorProduct.mapIncl E F φ : H ⊗[ℂ] K) :
            Completion (H ⊗[ℂ] K))‖ < ε := by
  let δ := min (ε / 3) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hclose : ψ ∈ closure (range ((↑) : (H ⊗[ℂ] K) → Completion (H ⊗[ℂ] K))) :=
    Completion.denseRange_coe ψ
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hclose δ hδ
  have hd : ‖ψ - (z : Completion (H ⊗[ℂ] K))‖ < δ := by
    simpa [dist_eq_norm, norm_sub_rev] using hz
  have hn : 0 < ‖(z : Completion (H ⊗[ℂ] K))‖ := by
    have hb := (norm_sub_norm_le ψ (z : Completion (H ⊗[ℂ] K))).trans hd.le
    rw [hψ] at hb
    linarith [show δ ≤ 1 / 2 from min_le_right _ _]
  obtain ⟨E, F, hEf, hFf, hsub⟩ := TensorProduct.exists_finite_submodule_of_setFinite
    {z} (Set.finite_singleton z)
  obtain ⟨w, hw⟩ := hsub (Set.mem_singleton z)
  let φ := ((‖z‖⁻¹ : ℝ) : ℂ) • w
  have hmap : TensorProduct.mapIncl E F φ = ((‖z‖⁻¹ : ℝ) : ℂ) • z := by
    exact ((TensorProduct.mapIncl E F).map_smul (Complex.ofReal ‖z‖⁻¹) w).trans
      (congrArg (fun q : H ⊗[ℂ] K => Complex.ofReal ‖z‖⁻¹ • q) hw)
  have hmapped :
      ((TensorProduct.mapIncl E F φ : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K)) =
        (‖z‖⁻¹ : ℝ) • (z : Completion (H ⊗[ℂ] K)) := by
    rw [hmap]
    exact (Completion.coe_smul _ _).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  obtain ⟨hnrm, hdist⟩ := normalize_near_unit hψ hn
  rw [Completion.norm_coe] at hnrm hdist
  have hφ : ‖φ‖ = 1 := by
    calc
      _ = ‖TensorProduct.mapIncl E F φ‖ := ((TensorProduct.mapInclIsometry E F).norm_map φ).symm
      _ = ‖((TensorProduct.mapIncl E F φ : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K))‖ :=
        (Completion.norm_coe _).symm
      _ = _ := by rw [hmapped]; exact hnrm
  refine ⟨E, F, hEf, hFf, φ, hφ, ?_⟩
  rw [hmapped]
  exact hdist.trans_lt (by linarith [show δ ≤ ε / 3 from min_le_left _ _])

/-- Approximation by a fixed pair of finite local supports is simultaneous for
every product-effect contraction on the completed tensor space. -/
theorem unitVector_finite_local_expectation_approx
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ψ : Completion (H ⊗[ℂ] K)) (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Submodule ℂ H) (F : Submodule ℂ K),
      Module.Finite ℂ E ∧ Module.Finite ℂ F ∧
        ∃ φ : E ⊗[ℂ] F, ‖φ‖ = 1 ∧
          let φ' : Completion (H ⊗[ℂ] K) := (TensorProduct.mapIncl E F φ : H ⊗[ℂ] K)
          ∀ T : Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H ⊗[ℂ] K), ‖T‖ ≤ 1 →
            ‖⟪ψ, T ψ⟫_ℂ - ⟪φ', T φ'⟫_ℂ‖ < ε := by
  obtain ⟨E, F, hE, hF, φ, hφ, hd⟩ :=
    unitVector_finite_local_support_approx ψ hψ (by linarith : 0 < ε / 2)
  refine ⟨E, F, hE, hF, φ, hφ, ?_⟩
  dsimp only
  intro T hT
  have hφ' : ‖((TensorProduct.mapIncl E F φ : H ⊗[ℂ] K) :
      Completion (H ⊗[ℂ] K))‖ = 1 := by
    rw [Completion.norm_coe]
    exact ((TensorProduct.mapInclIsometry E F).norm_map φ).trans hφ
  exact (vectorExpectation_distance T hT hψ hφ').trans_lt (by linarith)

#print axioms vectorExpectation_distance
#print axioms unitVector_finite_local_support_approx
#print axioms unitVector_finite_local_expectation_approx

end Journal.Gaussian
