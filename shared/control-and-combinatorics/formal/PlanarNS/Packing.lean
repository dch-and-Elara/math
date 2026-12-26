import Planar.Angles
import CapPacking.Geometry
import Separation.FractionalRejection

namespace Journal.PlanarNS

open Journal.Gaussian Journal.Planar
open scoped BigOperators InnerProductSpace

noncomputable section

private def spacing (n : ℕ) : ℝ := (2 * Real.pi) / (n : ℝ)

private theorem spacing_pos {n : ℕ} (hn : 0 < n) : 0 < spacing n :=
  div_pos (by positivity) (by exact_mod_cast hn)

private theorem spacing_mul_nat {n : ℕ} (hn : 0 < n) :
    spacing n * (n : ℝ) = 2 * Real.pi :=
  div_mul_cancel₀ _ (by exact_mod_cast hn.ne')

private def gridAngle {n : ℕ} (i : Fin n) : ℝ := spacing n * (i.val : ℝ)

private theorem gridAngle_range {n : ℕ} (i : Fin n) :
    0 ≤ gridAngle i ∧ gridAngle i < 2 * Real.pi := by
  have hs := spacing_pos i.isLt.pos
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  refine ⟨mul_nonneg hs.le (Nat.cast_nonneg _), ?_⟩
  exact (mul_lt_mul_of_pos_left hi hs).trans_eq (spacing_mul_nat i.isLt.pos)

/-- The `n` equally spaced planar directions. -/
def regularDirection {n : ℕ} (i : Fin n) : Signal 2 :=
  polarDirection (gridAngle i)

theorem regularDirection_norm {n : ℕ} (i : Fin n) : ‖regularDirection i‖ = 1 :=
  polarDirection_norm _

theorem regularDirection_injective (n : ℕ) :
    Function.Injective (regularDirection (n := n)) := by
  intro i j hij
  have hc := polarDirection_inner (gridAngle i) (gridAngle j)
  change ⟪regularDirection i, regularDirection j⟫_ℝ = _ at hc
  rw [hij, real_inner_self_eq_norm_sq, regularDirection_norm, one_pow] at hc
  have hi := gridAngle_range i
  have hj := gridAngle_range j
  have hzero := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hi.1, hj.2])
    (by linarith [hi.2, hj.1])).mp hc.symm
  have he : spacing n * (i.val : ℝ) = spacing n * (j.val : ℝ) := sub_eq_zero.mp hzero
  have hval := mul_left_cancel₀ (spacing_pos i.isLt.pos).ne' he
  exact Fin.ext (by exact_mod_cast hval)

private theorem exists_lift_of_angle_le {x y θ : ℝ}
    (hx₀ : 0 ≤ x) (hx : x < 2 * Real.pi) (hy₀ : 0 ≤ y) (hy : y < 2 * Real.pi)
    (h : InnerProductGeometry.angle (polarDirection x) (polarDirection y) ≤ θ) :
    ∃ k : ℤ, y - θ ≤ x + (k : ℝ) * (2 * Real.pi) ∧ x + (k : ℝ) * (2 * Real.pi) ≤ y + θ := by
  have hθ := (InnerProductGeometry.angle_nonneg _ _).trans h
  rw [polarDirection_angle hx₀ hx hy₀ hy, min_le_iff] at h
  rcases h with h | h
  · refine ⟨0, ?_, ?_⟩ <;> norm_num <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]
  · by_cases hxy : y ≤ x
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
      refine ⟨-1, ?_, ?_⟩ <;> norm_num <;> linarith only [h, hx, hy₀, hθ]
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hxy)))] at h
      refine ⟨1, ?_, ?_⟩ <;> norm_num <;> linarith only [h, hy, hx₀, hθ]

/-- A unit ball meets at most `m` points of the regular grid when the angular
cap diameter is less than `m` grid spacings. -/
theorem regularDirections_ball_card_le {a : ℝ} (ha : 1 < a) {n m : ℕ} (hn : 0 < n)
    (hm : (n : ℝ) * Real.arcsin (1 / a) < (m : ℝ) * Real.pi)
    (z : Signal 2) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, dist z (a • regularDirection i) < 1) : S.card ≤ m := by
  classical
  obtain hEmpty | ⟨i, hi⟩ := S.eq_empty_or_nonempty
  · simp [hEmpty]
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hz : 0 < ‖z‖ := by
    by_contra! h
    have hz₀ := norm_eq_zero.mp (le_antisymm h (norm_nonneg z))
    have hball := hS i hi
    rw [hz₀, dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha₀,
      regularDirection_norm, mul_one] at hball
    exact ha.not_gt hball
  let u := CapPacking.direction z hz
  obtain ⟨β, hβ₀, hβ, hpolar⟩ :=
    polarDirection_surj_unit (u : Signal 2) (CapPacking.unit_norm u)
  let θ := Real.arcsin (1 / a)
  have hθ : 0 ≤ θ := Real.arcsin_nonneg.mpr (by positivity)
  have hθπ : θ ≤ Real.pi := by linarith [Real.arcsin_le_pi_div_two (1 / a), Real.pi_pos]
  have hshift (j : ↑S) : ∃ k : ℤ,
      β - θ ≤ gridAngle j.val + (k : ℝ) * (2 * Real.pi) ∧
      gridAngle j.val + (k : ℝ) * (2 * Real.pi) ≤ β + θ := by
    let v : KernelBound.UnitSphere (Signal 2) :=
      ⟨regularDirection j.val, by
        rw [Metric.mem_sphere, dist_zero_right, regularDirection_norm]⟩
    have hc := CapPacking.ball_point_in_cap a ha z hz v
      (by simpa only [dist_comm] using hS j.val j.property)
    change Real.cos θ ≤ ⟪(u : Signal 2), regularDirection j.val⟫_ℝ at hc
    rw [← hpolar] at hc
    have hang : InnerProductGeometry.angle (polarDirection (gridAngle j.val)) (polarDirection β) ≤ θ := by
      rw [InnerProductGeometry.angle_comm, InnerProductGeometry.angle, polarDirection_norm,
        polarDirection_norm, mul_one, div_one]
      exact (Real.arccos_le_arccos hc).trans_eq (Real.arccos_cos hθ hθπ)
    exact exists_lift_of_angle_le (gridAngle_range j.val).1 (gridAngle_range j.val).2 hβ₀ hβ hang
  choose k hk using hshift
  let lift (j : ↑S) : ℤ := (j.val.val : ℤ) + k j * (n : ℤ)
  have hscale (j : ↑S) : spacing n * (lift j : ℝ) = gridAngle j.val + (k j : ℝ) * (2 * Real.pi) := by
    simp only [lift, Int.cast_add, Int.cast_mul, Int.cast_natCast, gridAngle, mul_add]
    rw [mul_left_comm (spacing n) (k j : ℝ), spacing_mul_nat hn]
  have hs := spacing_pos hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let lo := (β - θ) / spacing n
  let base : ℤ := ⌈lo⌉
  have hwidth : (β + θ) / spacing n < lo + (m : ℝ) := by
    have hdiam : 2 * θ < (m : ℝ) * spacing n := by
      rw [spacing, ← mul_div_assoc, lt_div_iff₀ hnR]
      change (n : ℝ) * θ < (m : ℝ) * Real.pi at hm
      linarith only [hm]
    dsimp only [lo]
    rw [div_lt_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
    linarith only [hdiam]
  have hlo (j : ↑S) : base ≤ lift j := Int.ceil_le.mpr
    ((div_le_iff₀ hs).mpr (by rw [mul_comm, hscale]; exact (hk j).1))
  have hhi (j : ↑S) : lift j < base + (m : ℤ) := by
    have hj : (lift j : ℝ) ≤ (β + θ) / spacing n :=
      (le_div_iff₀ hs).mpr (by rw [mul_comm, hscale]; exact (hk j).2)
    have hb : lo ≤ (base : ℝ) := Int.le_ceil lo
    have hcast : (lift j : ℝ) < (base : ℝ) + (m : ℝ) :=
      hj.trans_lt (hwidth.trans_le (add_le_add hb le_rfl))
    exact_mod_cast hcast
  let f (j : ↑S) : Fin m := ⟨(lift j - base).toNat, by
    have hl := hlo j
    have hu := hhi j
    omega⟩
  have hf : Function.Injective f := by
    intro j k' h
    have hv := congrArg Fin.val h
    change (lift j - base).toNat = (lift k' - base).toNat at hv
    have hj := hlo j
    have hk' := hlo k'
    have he : lift j = lift k' := by omega
    have hmod (l : ↑S) : lift l % (n : ℤ) = (l.val.val : ℤ) := by
      dsimp only [lift]
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l.val.isLt)]
    apply Subtype.ext
    apply Fin.ext
    exact_mod_cast (show (j.val.val : ℤ) = (k'.val.val : ℤ) by rw [← hmod j, ← hmod k', he])
  simpa using Fintype.card_le_of_injective f hf

/-- At a nonintegral angular quotient, a regular finite fractional packing has
strictly more total weight than the planar spherical code coefficient. -/
theorem exists_regular_packing_above_floor {a : ℝ} (ha : 1 < a)
    (hnon : Real.pi / Real.arcsin (1 / a) ≠ (⌊Real.pi / Real.arcsin (1 / a)⌋₊ : ℝ)) :
    ∃ m : ℕ, 0 < m ∧
      let n := ⌊Real.pi / Real.arcsin (1 / a)⌋₊ * m + 1
      Separation.ballWeightBound (regularDirection (n := n)) (fun _ => 1 / (m : ℝ)) a ∧
      (⌊Real.pi / Real.arcsin (1 / a)⌋₊ : ℝ) < ∑ _ : Fin n, 1 / (m : ℝ) := by
  let θ := Real.arcsin (1 / a)
  let N := ⌊Real.pi / θ⌋₊
  have hθ : 0 < θ := Real.arcsin_pos.mpr (by positivity)
  have hN : (N : ℝ) < Real.pi / θ :=
    lt_of_le_of_ne (Nat.floor_le (div_pos Real.pi_pos hθ).le) hnon.symm
  let gap := Real.pi - (N : ℝ) * θ
  have hgap : 0 < gap := sub_pos.mpr ((lt_div_iff₀ hθ).mp hN)
  obtain ⟨m, hm⟩ := exists_nat_gt (θ / gap)
  have hmR : 0 < (m : ℝ) := (div_pos hθ hgap).trans hm
  have hm₀ : 0 < m := by exact_mod_cast hmR
  let n := N * m + 1
  have hn : 0 < n := Nat.succ_pos _
  have hdiam : (n : ℝ) * θ < (m : ℝ) * Real.pi := by
    have h := (div_lt_iff₀ hgap).mp hm
    dsimp only [gap] at h
    dsimp only [n]
    push_cast
    linarith only [h]
  refine ⟨m, hm₀, ?_, ?_⟩
  · intro y S hS
    have hcard := regularDirections_ball_card_le ha hn hdiam y S hS
    change (∑ _j ∈ S, 1 / (m : ℝ)) ≤ 1
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact (div_le_one hmR).mpr (by exact_mod_cast hcard)
  · change (N : ℝ) < ∑ _ : Fin n, 1 / (m : ℝ)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one_div]
    apply (lt_div_iff₀ hmR).mpr
    dsimp only [n]
    push_cast
    linarith

end

end Journal.PlanarNS