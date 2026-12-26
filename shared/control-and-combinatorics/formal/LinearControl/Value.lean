import LinearControl.Cost

namespace Journal.LinearControl

open Journal.Gaussian
open scoped ENNReal

/-- The isotropic sender and its affine posterior-mean receiver, at any slope. -/
noncomputable def slopeAffinePolicy (d : ℕ) (σ a : ℝ) : AffinePolicy d where
  senderLinear := a • ContinuousLinearMap.id ℝ (Signal d)
  senderConstant := 0
  receiverLinear := decoderSlope σ a • ContinuousLinearMap.id ℝ (Signal d)
  receiverConstant := 0

private theorem affineRealCost_slope (d : ℕ) (σ t a : ℝ) :
    affineRealCost σ t (slopeAffinePolicy d σ a) = (d : ℝ) * σ ^ 2 * affineScalar σ t a := by
  let β := decoderSlope σ a
  let I : Op d := LinearMap.id
  have he : a • I - I = (a - 1) • I := by rw [sub_smul, one_smul]
  have hr : (I - β • I).comp (a • I) = ((1 - β) * a) • I := by
    apply LinearMap.ext
    intro x
    change a • x - β • (a • x) = ((1 - β) * a) • x
    calc
      _ = (1 : ℝ) • (a • x) - β • (a • x) := by rw [one_smul]
      _ = (1 - β) • (a • x) := (sub_smul _ _ _).symm
      _ = _ := smul_smul _ _ _
  change t * (σ ^ 2 * hsSq (a • I - I) + ‖(0 : Signal d)‖ ^ 2) +
    (σ ^ 2 * hsSq ((I - β • I).comp (a • I)) + hsSq (β • I) +
      ‖(0 : Signal d) - (β • ContinuousLinearMap.id ℝ (Signal d)) 0 - 0‖ ^ 2) = _
  rw [he, hr]
  simp only [I, hsSq_smul_id, map_zero, sub_zero, norm_zero, zero_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, add_zero]
  calc
    _ = (d : ℝ) * (σ ^ 2 * (t * (1 - a) ^ 2) +
        (σ ^ 2 * ((1 - β) * a) ^ 2 + β ^ 2)) := by ring
    _ = _ := by
      rw [show σ ^ 2 * ((1 - β) * a) ^ 2 + β ^ 2 =
        σ ^ 2 * (a ^ 2 / (1 + σ ^ 2 * a ^ 2)) from decoderSlope_identity σ a]
      unfold affineScalar
      ring

theorem slopeAffinePolicy_cost (d : ℕ) (σ t a : ℝ) (ht : 0 ≤ t) :
    policyCost σ t (slopeAffinePolicy d σ a).toDeterministic.toNonSignaling =
      ENNReal.ofReal ((d : ℝ) * σ ^ 2 * affineScalar σ t a) := by
  rw [affinePolicy_cost σ t ht, affineRealCost_slope]

/-- Every actual affine strategy is bounded below by the scalar minimum,
including affine strategies with arbitrary offsets and singular senders. -/
theorem affinePolicy_cost_ge_scalar {d : ℕ} (σ t : ℝ) (ht : 0 ≤ t) (p : AffinePolicy d) :
    ENNReal.ofReal ((d : ℝ) * σ ^ 2 * affineScalar σ t (affineSlope σ t)) ≤
      policyCost σ t p.toDeterministic.toNonSignaling := by
  rw [affinePolicy_cost σ t ht]
  apply ENNReal.ofReal_le_ofReal
  have hbase := affine_homogeneous_bound σ t ht p.senderLinear.toLinearMap p.receiverLinear.toLinearMap
  unfold affineRealCost
  exact hbase.trans (add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) ht)
    (le_add_of_nonneg_right (sq_nonneg _)))

/-- Exact affine baseline in the physical Gaussian channel. The only
restriction is the model's nonnegative effort tariff. -/
theorem affineValue_eq_of_nonneg (d : ℕ) (σ t : ℝ) (ht : 0 ≤ t) :
    affineValue d σ t =
      ENNReal.ofReal ((d : ℝ) * σ ^ 2 * affineScalar σ t (affineSlope σ t)) := by
  apply le_antisymm
  · let p := slopeAffinePolicy d σ (affineSlope σ t)
    let q : {q : AffinePolicy d // FiniteActionMoments σ q.toDeterministic.toNonSignaling} :=
      ⟨p, affinePolicy_finiteActionMoments σ p⟩
    exact (iInf_le (fun q : {q : AffinePolicy d //
      FiniteActionMoments σ q.toDeterministic.toNonSignaling} =>
        policyCost σ t q.1.toDeterministic.toNonSignaling) q).trans_eq
          (slopeAffinePolicy_cost d σ t (affineSlope σ t) ht)
  · exact le_iInf fun p => affinePolicy_cost_ge_scalar σ t ht p.1

theorem affineValue_toReal_eq (d : ℕ) (σ t : ℝ) (ht : 0 ≤ t) :
    (affineValue d σ t).toReal = (d : ℝ) * σ ^ 2 * affineScalar σ t (affineSlope σ t) := by
  rw [affineValue_eq_of_nonneg d σ t ht, ENNReal.toReal_ofReal]
  unfold affineScalar
  positivity

/-- The actual isotropic affine policy attains the infimum. -/
theorem affineSlope_policy_attains (d : ℕ) (σ t : ℝ) (ht : 0 ≤ t) :
    policyCost σ t (slopeAffinePolicy d σ (affineSlope σ t)).toDeterministic.toNonSignaling =
      affineValue d σ t := by
  rw [slopeAffinePolicy_cost d σ t (affineSlope σ t) ht, affineValue_eq_of_nonneg d σ t ht]

/-- With the model's `ENNReal.ofReal` convention the baseline formula also
extends to nonpositive real tariffs. -/
theorem affineValue_eq (d : ℕ) (σ t : ℝ) :
    affineValue d σ t =
      ENNReal.ofReal ((d : ℝ) * σ ^ 2 * affineScalar σ t (affineSlope σ t)) := by
  by_cases ht : 0 ≤ t
  · exact affineValue_eq_of_nonneg d σ t ht
  · have h0 : affineScalar σ 0 (affineSlope σ 0) = 0 := by
      apply le_antisymm
      · simpa [affineScalar] using (affineSlope_spec σ (t := 0) le_rfl).2 0
      · unfold affineScalar
        positivity
    have hsame : affineValue d σ t = affineValue d σ 0 := by
      unfold affineValue policyCost
      simp only [ENNReal.ofReal_eq_zero.mpr (lt_of_not_ge ht).le, ENNReal.ofReal_zero]
    rw [hsame, affineValue_eq_of_nonneg d σ 0 le_rfl, h0, mul_zero, ENNReal.ofReal_zero]
    symm
    have hs : affineScalar σ t (affineSlope σ t) = t := by
      simp [affineSlope, ht, affineScalar]
    rw [hs]
    exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (lt_of_not_ge ht).le)

#print axioms Journal.LinearControl.slopeAffinePolicy_cost
#print axioms Journal.LinearControl.affineValue_eq
#print axioms Journal.LinearControl.affineValue_toReal_eq
#print axioms Journal.LinearControl.affineSlope_policy_attains

end Journal.LinearControl
