import Cell.Geometry
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

namespace Journal.Cell

open Matrix
open scoped BigOperators Matrix Topology

abbrev ReceiverMatrix := Matrix (Fin 5) (Fin 5) ℝ

/-- The squared Schmidt coefficients of the fixed state in r2 §7.3. -/
noncomputable def spectrum (k : Fin 5) : ℝ := if k = 0 then 21 / 100 else 79 / 400

theorem spectrum_pos (k : Fin 5) : 0 < spectrum k := by
  unfold spectrum
  split <;> norm_num

@[simp] theorem spectrum_zero : spectrum 0 = 21 / 100 := by simp [spectrum]

@[simp] theorem spectrum_succ (k : Fin 4) : spectrum k.succ = 79 / 400 := by simp [spectrum]

noncomputable def receiver : ReceiverMatrix := diagonal spectrum

noncomputable def projection (i : Fin 120) : ReceiverMatrix := vecMulVec (ray i) (ray i)

noncomputable def denominator : ℝ := cStar / (21 / 100) + (1 - cStar) / (79 / 400)

noncomputable def activationWeight : ℝ := 1 / denominator

noncomputable def receiverWeight : ℝ := 21 / 100 * cStar + 79 / 400 * (1 - cStar)

noncomputable def substate (i : Fin 120) : ReceiverMatrix := activationWeight • projection i

theorem denominator_pos : 0 < denominator := by
  have hc : 0 < cStar := by linarith [cStar_bounds.1]
  have hc' : 0 < 1 - cStar := by linarith [cStar_bounds.2]
  unfold denominator
  positivity

theorem activationWeight_pos : 0 < activationWeight := one_div_pos.mpr denominator_pos

theorem receiverWeight_pos : 0 < receiverWeight := by
  have hc : 0 < cStar := by linarith [cStar_bounds.1]
  have hc' : 0 < 1 - cStar := by linarith [cStar_bounds.2]
  unfold receiverWeight
  positivity

theorem activationWeight_gt : 1 / 5 < activationWeight := by
  unfold activationWeight
  apply (lt_div_iff₀ denominator_pos).mpr
  unfold denominator
  linarith [cStar_bounds.1]

theorem receiver_posDef : receiver.PosDef := posDef_diagonal_iff.mpr spectrum_pos

theorem receiver_trace : receiver.trace = 1 := by
  simp [receiver, Fin.sum_univ_succ]
  norm_num [spectrum]

private theorem ray_dot_self (i : Fin 120) : ray i ⬝ᵥ ray i = 1 := ray_unit i

theorem projection_psd (i : Fin 120) : (projection i).PosSemidef := by
  simpa [projection] using (posSemidef_vecMulVec_self_star (ray i))

theorem projection_idempotent (i : Fin 120) : projection i * projection i = projection i := by
  simp [projection, vecMulVec_mul_vecMulVec, ray_dot_self]

theorem projection_trace (i : Fin 120) : (projection i).trace = 1 := by
  simp [projection, ray_dot_self]

theorem projection_image (i : Fin 120) (x : Fin 5 → ℝ) :
    (∃ y, projection i *ᵥ y = x) ↔ ∃ s : ℝ, s • ray i = x := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨ray i ⬝ᵥ y, ?_⟩
    simp [projection, vecMulVec_mulVec]
  · rintro ⟨s, rfl⟩
    refine ⟨s • ray i, ?_⟩
    simp [projection, mulVec_smul, vecMulVec_mulVec, ray_dot_self]

theorem projection_rank (i : Fin 120) : (projection i).rank = 1 := by
  refine le_antisymm (Matrix.rank_vecMulVec_le (ray i) (ray i)) ?_
  change 0 < (projection i).rank
  rw [← Matrix.finrank_range_mulVecLin]
  have hr : ray i ∈ (projection i).mulVecLin.range :=
    (projection_image i (ray i)).mpr ⟨1, one_smul _ _⟩
  refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨ray i, hr⟩, ?_⟩
  intro hz
  have he : ray i = 0 := congrArg Subtype.val hz
  have hu := ray_dot_self i
  simp [he] at hu

theorem projections_conflict {a : ℝ} (ha : 2 < a) (ha' : a < 21 / 10)
    {i j : Fin 120} (h : StrictConflict a i j) : projection i * projection j = 0 := by
  have hz : ray i ⬝ᵥ ray j = 0 := conflict_ray_orthogonal ha ha' h
  simp [projection, vecMulVec_mul_vecMulVec, hz]

private theorem ray_head_prod (i : Fin 120) : ray i 0 * ray i 0 = cStar := by
  simp only [ray, Fin.cons_zero]
  rw [← sq, Real.sq_sqrt (by linarith [cStar_bounds.1] : 0 ≤ cStar)]

private theorem ray_tail_prod (i : Fin 120) :
    (∑ k : Fin 4, ray i k.succ * ray i k.succ) = 1 - cStar := by
  have hu := ray_unit i
  rw [Fin.sum_univ_succ, ray_head_prod] at hu
  linarith

private theorem ray_weighted (i : Fin 120) (f : ℝ → ℝ) :
    (∑ k : Fin 5, f (spectrum k) * (ray i k * ray i k)) =
      f (21 / 100) * cStar + f (79 / 400) * (1 - cStar) := by
  rw [Fin.sum_univ_succ, spectrum_zero, ray_head_prod]
  simp only [spectrum_succ, ← Finset.mul_sum, ray_tail_prod]

theorem receiver_projection_trace (i : Fin 120) : (receiver * projection i).trace = receiverWeight := by
  rw [receiver, projection, mul_vecMulVec, trace_vecMulVec, receiverWeight]
  simpa only [mulVec_diagonal, Pi.mul_apply, dotProduct, mul_assoc, id_eq] using ray_weighted i id

theorem substate_trace (i : Fin 120) : (substate i).trace = activationWeight := by
  simp [substate, projection, ray_dot_self]

theorem substate_psd (i : Fin 120) : (substate i).PosSemidef :=
  (projection_psd i).smul activationWeight_pos.le

theorem projection_fixes_substate (i : Fin 120) :
    projection i * substate i = substate i ∧ substate i * projection i = substate i := by
  simp [substate, projection_idempotent]

private theorem diagonal_quadratic (x : Fin 5 → ℝ) :
    x ⬝ᵥ (receiver *ᵥ x) = ∑ k, spectrum k * (x k) ^ 2 := by
  rw [receiver, dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  rw [mulVec_diagonal]
  ring

private theorem projection_quadratic (i : Fin 120) (x : Fin 5 → ℝ) :
    x ⬝ᵥ (projection i *ᵥ x) = (ray i ⬝ᵥ x) ^ 2 := by
  rw [projection, vecMulVec_mulVec]
  simp [dotProduct_smul, dotProduct_comm x (ray i), sq]

theorem ray_dual_sum (i : Fin 120) :
    (∑ k, (ray i k) ^ 2 / spectrum k) = denominator := by
  convert ray_weighted i (fun t => t⁻¹) using 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [div_eq_mul_inv, sq, mul_comm]
  · unfold denominator
    simp only [div_eq_mul_inv]
    ring

private theorem weighted_cauchy (i : Fin 120) (x : Fin 5 → ℝ) :
    (ray i ⬝ᵥ x) ^ 2 ≤ denominator * (x ⬝ᵥ (receiver *ᵥ x)) := by
  let u (k : Fin 5) := ray i k / Real.sqrt (spectrum k)
  let v (k : Fin 5) := Real.sqrt (spectrum k) * x k
  have hu (k) : u k ^ 2 = (ray i k) ^ 2 / spectrum k := by
    dsimp only [u]
    rw [div_pow, Real.sq_sqrt (spectrum_pos k).le]
  have hv (k) : v k ^ 2 = spectrum k * (x k) ^ 2 := by
    dsimp only [v]
    rw [mul_pow, Real.sq_sqrt (spectrum_pos k).le]
  have huv (k) : u k * v k = ray i k * x k := by
    dsimp only [u, v]
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (spectrum_pos k)).ne']
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [show ray i ⬝ᵥ x = ∑ k, ray i k * x k from rfl]
  simpa only [hu, hv, huv, ray_dual_sum, ← diagonal_quadratic] using hc

theorem substate_dominated (i : Fin 120) : (receiver - substate i).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact receiver_posDef.isHermitian.sub (substate_psd i).isHermitian
  · intro x
    simp only [star_trivial, sub_mulVec, dotProduct_sub, substate, smul_mulVec, dotProduct_smul,
      projection_quadratic, sub_nonneg, smul_eq_mul]
    rw [activationWeight, one_div, inv_mul_eq_div]
    exact (div_le_iff₀ denominator_pos).mpr (by simpa [mul_comm] using weighted_cauchy i x)

theorem weights_order : 0 < activationWeight ∧ activationWeight ≤ receiverWeight ∧ receiverWeight ≤ 1 := by
  refine ⟨activationWeight_pos, ?_, ?_⟩
  · have hq : ray 0 ⬝ᵥ (receiver *ᵥ ray 0) = receiverWeight := by
      rw [diagonal_quadratic, receiverWeight]
      simpa only [sq, id_eq] using ray_weighted 0 id
    have he := (substate_dominated 0).dotProduct_mulVec_nonneg (ray 0)
    simpa only [star_trivial, sub_mulVec, dotProduct_sub, substate, smul_mulVec, dotProduct_smul,
      projection_quadratic, sub_nonneg, smul_eq_mul, ray_dot_self, one_pow, mul_one, hq] using he
  · unfold receiverWeight
    linarith [cStar_bounds.2]

/-- The reciprocal Rayleigh denominator is attained and is maximal among
    multiples of the same rank-one projection dominated by the receiver. -/
theorem activationWeight_maximal (i : Fin 120) {s : ℝ}
    (h : (receiver - s • projection i).PosSemidef) : s ≤ activationWeight := by
  let x (k : Fin 5) := ray i k / spectrum k
  have hx : ray i ⬝ᵥ x = denominator := by
    rw [dotProduct, ← ray_dual_sum i]
    apply Finset.sum_congr rfl
    intro k _
    simp only [x, ← mul_div_assoc, sq]
  have hq : x ⬝ᵥ (receiver *ᵥ x) = denominator := by
    rw [diagonal_quadratic, ← ray_dual_sum i]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [x]
    field_simp [(spectrum_pos k).ne']
  have hh := h.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    projection_quadratic, hx, hq, sub_nonneg] at hh
  have hD := denominator_pos
  rw [activationWeight, le_div_iff₀ hD]
  apply le_of_mul_le_mul_right _ hD
  calc
    (s * denominator) * denominator = s * denominator ^ 2 := by ring
    _ ≤ denominator := hh
    _ = 1 * denominator := by ring

noncomputable def steeringWeight (a : ℝ) (i : Fin 120) : ℝ :=
  (substate i).trace ^ (a - 1) / (receiver * projection i).trace ^ (a - 2)

noncomputable def totalSteering (a : ℝ) : ℝ := ∑ i : Fin 120, steeringWeight a i

theorem totalSteering_formula (a : ℝ) :
    totalSteering a = 120 * (activationWeight ^ (a - 1) / receiverWeight ^ (a - 2)) := by
  simp [totalSteering, steeringWeight, substate_trace, receiver_projection_trace]

theorem totalSteering_continuous : Continuous totalSteering := by
  rw [show totalSteering = fun a => 120 *
    (activationWeight ^ (a - 1) / receiverWeight ^ (a - 2)) from funext totalSteering_formula]
  exact continuous_const.mul
    (((Real.continuous_const_rpow activationWeight_pos.ne').comp (continuous_id.sub continuous_const)).div
      ((Real.continuous_const_rpow receiverWeight_pos.ne').comp (continuous_id.sub continuous_const))
      (fun _ => (Real.rpow_pos_of_pos receiverWeight_pos _).ne'))

theorem totalSteering_at_two : 24 < totalSteering 2 := by
  rw [totalSteering_formula]
  norm_num [Real.rpow_zero, Real.rpow_one]
  linarith [activationWeight_gt]

set_option maxRecDepth 4096 in
/-- One right neighborhood has both the conflict rule and strict steering gain. -/
theorem strictSteering_neighborhood :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, 2 < a → a < 2 + δ →
      a < 21 / 10 ∧ (∀ i j, StrictConflict a i j → projection i * projection j = 0) ∧
      24 < totalSteering a := by
  have hh : ∀ᶠ a in 𝓝 (2 : ℝ), 24 < totalSteering a :=
    show {a : ℝ | 24 < totalSteering a} ∈ 𝓝 (2 : ℝ) from
      (isOpen_lt (continuous_const (y := (24 : ℝ))) totalSteering_continuous).mem_nhds
        (show (2 : ℝ) ∈ {a : ℝ | 24 < totalSteering a} from totalSteering_at_two)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨min ε (1 / 10), lt_min hε (by norm_num), ?_⟩
  intro a ha hb
  have hεa : a < 2 + ε := hb.trans_le (add_le_add_right (min_le_left ..) 2)
  have hcap : a < 21 / 10 := by
    have hc := hb.trans_le (add_le_add_right (min_le_right ε (1 / 10)) 2)
    linarith
  refine ⟨hcap, fun _ _ h => projections_conflict ha hcap h, he ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ha)]
  linarith

#print axioms receiver_posDef
#print axioms projection_image
#print axioms projection_rank
#print axioms projections_conflict
#print axioms substate_dominated
#print axioms activationWeight_maximal
#print axioms weights_order
#print axioms strictSteering_neighborhood

end Journal.Cell
