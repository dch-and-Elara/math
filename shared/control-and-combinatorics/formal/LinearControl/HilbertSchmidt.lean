import Gaussian.AffineSlope
import Gaussian.GaussianModel
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Journal.LinearControl

open Journal.Gaussian
open scoped BigOperators RealInnerProductSpace

abbrev Op (d : ℕ) := Signal d →ₗ[ℝ] Signal d

noncomputable def hsSq {d : ℕ} (A : Op d) : ℝ :=
  ∑ i : Fin d, ‖A (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2

private theorem sum_norm_apply_eq_adjoint {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Op d) (b : OrthonormalBasis ι ℝ (Signal d)) (c : OrthonormalBasis κ ℝ (Signal d)) :
    (∑ i, ‖A (b i)‖ ^ 2) = ∑ j, ‖A.adjoint (c j)‖ ^ 2 := by
  calc
    _ = ∑ i, ∑ j, ⟪c j, A (b i)⟫ ^ 2 :=
      Finset.sum_congr rfl (fun i _ => (c.sum_sq_inner_right (A (b i))).symm)
    _ = ∑ j, ∑ i, ⟪A.adjoint (c j), b i⟫ ^ 2 := by
      rw [Finset.sum_comm]
      simp only [LinearMap.adjoint_inner_left]
    _ = _ := Finset.sum_congr rfl (fun j _ => b.sum_sq_inner_left _)

theorem hsSq_eq_adjoint_rows {d : ℕ} (A : Op d) :
    hsSq A = ∑ j : Fin d, ‖A.adjoint (EuclideanSpace.basisFun (Fin d) ℝ j)‖ ^ 2 :=
  sum_norm_apply_eq_adjoint A _ _

theorem hsSq_eq_basis {d : ℕ} {ι : Type*} [Fintype ι]
    (A : Op d) (b : OrthonormalBasis ι ℝ (Signal d)) :
    hsSq A = ∑ i, ‖A (b i)‖ ^ 2 :=
  (hsSq_eq_adjoint_rows A).trans (sum_norm_apply_eq_adjoint A b _).symm

theorem sum_norm_apply_orthonormal_le {d : ℕ} {ι : Type*} [Fintype ι]
    (A : Op d) (v : ι → Signal d) (hv : Orthonormal ℝ v) :
    (∑ i, ‖A (v i)‖ ^ 2) ≤ hsSq A := by
  let c := EuclideanSpace.basisFun (Fin d) ℝ
  calc
    _ = ∑ i, ∑ j, ⟪c j, A (v i)⟫ ^ 2 :=
      Finset.sum_congr rfl (fun i _ => (c.sum_sq_inner_right _).symm)
    _ = ∑ j, ∑ i, ⟪v i, A.adjoint (c j)⟫ ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [LinearMap.adjoint_inner_right, real_inner_comm]
    _ ≤ ∑ j, ‖A.adjoint (c j)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      simpa using hv.sum_inner_products_le (s := Finset.univ) (A.adjoint (c j))
    _ = hsSq A := (hsSq_eq_adjoint_rows A).symm

theorem hsSq_smul_id (d : ℕ) (a : ℝ) :
    hsSq (a • (LinearMap.id : Op d)) = (d : ℝ) * a ^ 2 := by
  simp [hsSq, norm_smul, Real.norm_eq_abs, sq_abs, nsmul_eq_mul]

/-- The scalar affine posterior coefficient for the output of a slope `a`. -/
noncomputable def decoderSlope (σ a : ℝ) : ℝ :=
  (σ ^ 2 * a ^ 2) / (1 + σ ^ 2 * a ^ 2)

theorem decoderSlope_identity (σ a : ℝ) :
    σ ^ 2 * ((1 - decoderSlope σ a) * a) ^ 2 + decoderSlope σ a ^ 2 =
      σ ^ 2 * (a ^ 2 / (1 + σ ^ 2 * a ^ 2)) := by
  have h : 0 < 1 + σ ^ 2 * a ^ 2 := by positivity
  unfold decoderSlope
  field_simp [h.ne']
  ring

private theorem unit_quadratic_bound {d : ℕ} (f v : Signal d) (hf : ‖f‖ = 1)
    {s : ℝ} (hs : 0 ≤ s) : s / (1 + s) ≤ s * ‖f - v‖ ^ 2 + ‖v‖ ^ 2 := by
  have hd : 0 < 1 + s := by linarith
  have hb : 0 ≤ s / (1 + s) := div_nonneg hs hd.le
  have he :
      s * ‖f - v‖ ^ 2 + ‖v‖ ^ 2 - s / (1 + s) =
        (1 + s) * ‖v - (s / (1 + s)) • f‖ ^ 2 := by
    simp only [norm_sub_sq_real, hf, one_pow, norm_smul, Real.norm_eq_abs, mul_one,
      sq_abs, inner_smul_right, real_inner_comm v f]
    field_simp [hd.ne']
    ring
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg hd.le (sq_nonneg _))

/-- The lower bound on the homogeneous cost. Diagonalize the sender's Gram
operator, and apply Bessel's inequality only on its nonzero image directions.
The zero singular directions therefore require no inversion or extension. -/
theorem affine_homogeneous_bound {d : ℕ} (σ t : ℝ) (ht : 0 ≤ t) (A B : Op d) :
    (d : ℝ) * σ ^ 2 * affineScalar σ t (affineSlope σ t) ≤
      t * (σ ^ 2 * hsSq (A - LinearMap.id)) +
        (σ ^ 2 * hsSq ((LinearMap.id - B).comp A) + hsSq B) := by
  classical
  let hA := LinearMap.isSymmetric_adjoint_comp_self A
  let hd : Module.finrank ℝ (Signal d) = d := finrank_euclideanSpace_fin
  let e := hA.eigenvectorBasis hd
  let a (i : Fin d) : ℝ := ‖A (e i)‖
  let f (i : Fin d) : Signal d := (a i)⁻¹ • A (e i)
  let J := {i : Fin d // 0 < a i}
  let g (i : Fin d) : ℝ := if 0 < a i then ‖B (f i)‖ ^ 2 else 0
  have hfunit (i : Fin d) (hi : 0 < a i) : ‖f i‖ = 1 := by
    rw [show f i = (a i)⁻¹ • A (e i) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hi), ← show a i = ‖A (e i)‖ from rfl, inv_mul_cancel₀ hi.ne']
  have hfor : Orthonormal ℝ (fun j : J => f j.val) := by
    refine ⟨fun j => hfunit j.val j.property, ?_⟩
    intro i j hij
    have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hinner : ⟪A (e i.val), A (e j.val)⟫ = 0 := by
      rw [← LinearMap.adjoint_inner_right]
      change ⟪e i.val, (A.adjoint.comp A) (e j.val)⟫ = 0
      rw [show (A.adjoint.comp A) (e j.val) = hA.eigenvalues hd j.val • e j.val from
        hA.apply_eigenvectorBasis hd j.val, inner_smul_right,
        e.orthonormal.inner_eq_zero hij', mul_zero]
    change ⟪f i.val, f j.val⟫ = 0
    simp [f, inner_smul_left, inner_smul_right, hinner]
  have hgsum : (∑ i, g i) ≤ hsSq B := by
    have hsub : (∑ i, g i) = ∑ j : J, ‖B (f j.val)‖ ^ 2 := by
      unfold g
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    rw [hsub]
    exact sum_norm_apply_orthonormal_le B _ hfor
  have heffort (i : Fin d) : (1 - a i) ^ 2 ≤ ‖(A - LinearMap.id : Op d) (e i)‖ ^ 2 := by
    change (1 - ‖A (e i)‖) ^ 2 ≤ ‖A (e i) - e i‖ ^ 2
    have h := abs_norm_sub_norm_le (e i) (A (e i))
    rw [e.orthonormal.norm_eq_one, norm_sub_rev] at h
    exact (sq_le_sq).mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h)
  have hreceiver (i : Fin d) :
      σ ^ 2 * (a i ^ 2 / (1 + σ ^ 2 * a i ^ 2)) ≤
        σ ^ 2 * ‖((LinearMap.id - B).comp A) (e i)‖ ^ 2 + g i := by
    by_cases hi : 0 < a i
    · have he : a i • f i = A (e i) := by
        simp [f, smul_smul, mul_inv_cancel₀ hi.ne']
      have hcomp : ((LinearMap.id - B).comp A) (e i) = a i • (f i - B (f i)) := by
        change A (e i) - B (A (e i)) = _
        rw [← he, smul_sub, map_smul]
      rw [hcomp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      change _ ≤ _ + (if 0 < a i then ‖B (f i)‖ ^ 2 else 0)
      rw [ite_eq_left hi]
      rw [show σ ^ 2 * (a i ^ 2 / (1 + σ ^ 2 * a i ^ 2)) =
        (σ ^ 2 * a i ^ 2) / (1 + σ ^ 2 * a i ^ 2) by ring]
      simpa only [← mul_assoc] using
        unit_quadratic_bound (f i) (B (f i)) (hfunit i hi) (s := σ ^ 2 * a i ^ 2) (by positivity)
    · have hz : a i = 0 := le_antisymm (le_of_not_gt hi) (norm_nonneg _)
      rw [hz]
      simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div, mul_zero]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by simp [g, hi])
  have hpt (i : Fin d) : σ ^ 2 * affineScalar σ t (affineSlope σ t) ≤
      t * (σ ^ 2 * ‖(A - LinearMap.id : Op d) (e i)‖ ^ 2) +
        (σ ^ 2 * ‖((LinearMap.id - B).comp A) (e i)‖ ^ 2 + g i) := by
    calc
      _ ≤ σ ^ 2 * affineScalar σ t (a i) :=
        mul_le_mul_of_nonneg_left ((affineSlope_spec σ ht).2 _) (sq_nonneg _)
      _ ≤ _ := by
        unfold affineScalar
        have he' := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (heffort i) (sq_nonneg σ)) ht
        linarith only [he', hreceiver i]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← hsSq_eq_basis _ e] at hsum
  linarith only [hsum, hgsum]

#print axioms Journal.LinearControl.affine_homogeneous_bound

end Journal.LinearControl
