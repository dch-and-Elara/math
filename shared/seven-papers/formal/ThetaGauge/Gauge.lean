import Width.WeightedTheta
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz

open scoped Matrix BigOperators
open Set

namespace ThetaGauge

variable {V D : Type*} [Fintype V] [Fintype D]

/-- The absolute weighted theta gauge of the guard. -/
noncomputable def W (Q : V → V → Prop) (x : V → ℝ) : ℝ :=
  Width.weightedTheta Q (fun i => |x i|)

def positiveUnit (Q : V → V → Prop) : Set (V → ℝ) :=
  {x | 0 ≤ x ∧ W Q x = 1}

theorem W_of_nonneg (Q : V → V → Prop) {x : V → ℝ} (hx : 0 ≤ x) :
    W Q x = Width.weightedTheta Q x := by
  unfold W
  congr 1
  exact funext fun i => abs_of_nonneg (hx i)

theorem overlap_sq_le_one (h v : D → ℝ) (hh : h ⬝ᵥ h = 1) (hv : v ⬝ᵥ v = 1) :
    (h ⬝ᵥ v)^2 ≤ 1 := by
  simpa [hh] using Width.bessel (I := Unit) h (fun _ => v) (fun _ => hv)
    (fun a b hne => (hne (Subsingleton.elim a b)).elim)

variable (Q : V → V → Prop) (hq : ∀ i j, Q i j → i ≠ j)

theorem le_weightedTheta_of_witness (w : V → ℝ) (hw : 0 ≤ w)
    (h : D → ℝ) (v : V → D → ℝ) (hh : h ⬝ᵥ h = 1) (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (ho : ∀ i j, Q i j → v i ⬝ᵥ v j = 0) :
    (∑ i, w i * (h ⬝ᵥ v i)^2) ≤ Width.weightedTheta Q w :=
  le_csSup (Width.thetaValues_bddAbove Q w hw)
    (Width.thetaValues_of_witness Q w h v hh hv ho)

include hq

theorem weightedTheta_isLUB (w : V → ℝ) (hw : 0 ≤ w) :
    IsLUB (Width.thetaValues Q w) (Width.weightedTheta Q w) :=
  isLUB_csSup (Width.thetaValues_nonempty Q hq w) (Width.thetaValues_bddAbove Q w hw)

theorem weightedTheta_mono {x y : V → ℝ} (hy : 0 ≤ y) (hxy : x ≤ y) :
    Width.weightedTheta Q x ≤ Width.weightedTheta Q y := by
  apply csSup_le (Width.thetaValues_nonempty Q hq _)
  rintro _ ⟨d,h,v,hh,hv,ho,rfl⟩
  apply le_trans _ (le_weightedTheta_of_witness Q y hy h v hh hv ho)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hxy i) (sq_nonneg _)

theorem W_mono_abs {x y : V → ℝ} (hxy : ∀ i, |x i| ≤ |y i|) : W Q x ≤ W Q y :=
  weightedTheta_mono Q hq (fun i => abs_nonneg (y i)) hxy

theorem W_mono {x y : V → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : W Q x ≤ W Q y := by
  apply W_mono_abs Q hq
  intro i
  simpa [abs_of_nonneg (hx i), abs_of_nonneg ((hx i).trans (hxy i))] using hxy i

theorem abs_apply_le_W (x : V → ℝ) (i : V) : |x i| ≤ W Q x := by
  classical
  let e (j : V) : V → ℝ := Pi.single j 1
  have he (j k : V) : e j ⬝ᵥ e k = if j = k then 1 else 0 := by
    by_cases h : j = k
    · subst k
      simp [e, dotProduct, Pi.single_apply]
    · simp [e, dotProduct, Pi.single_apply, h, Ne.symm h]
  have hw := le_weightedTheta_of_witness Q (fun j => |x j|) (fun j => abs_nonneg _)
    (e i) e (by simp [he]) (fun j => by simp [he])
    (fun j k hjk => by simp [he, hq j k hjk])
  simpa [W, he, ite_pow, eq_comm] using hw

theorem W_nonneg (x : V → ℝ) : 0 ≤ W Q x := by
  obtain ⟨a,ha⟩ := Width.thetaValues_nonempty Q hq (fun i => |x i|)
  have ha0 : 0 ≤ a := by
    obtain ⟨d,h,v,_,_,_,rfl⟩ := ha
    exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  exact ha0.trans (le_csSup (Width.thetaValues_bddAbove Q _ (fun i => abs_nonneg _)) ha)

theorem W_le_sum_abs (x : V → ℝ) : W Q x ≤ ∑ i, |x i| := by
  apply csSup_le (Width.thetaValues_nonempty Q hq _)
  rintro _ ⟨d,h,v,hh,hv,_,rfl⟩
  exact Finset.sum_le_sum fun i _ => by
    simpa using mul_le_mul_of_nonneg_left (overlap_sq_le_one h (v i) hh (hv i)) (abs_nonneg (x i))

@[simp] theorem W_zero : W Q (0 : V → ℝ) = 0 := by
  apply le_antisymm _ (W_nonneg Q hq _)
  simpa using W_le_sum_abs Q hq (0 : V → ℝ)

theorem W_eq_zero_iff (x : V → ℝ) : W Q x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    exact abs_eq_zero.mp (le_antisymm (h ▸ abs_apply_le_W Q hq x i) (abs_nonneg _))
  · rintro rfl
    exact W_zero Q hq

theorem W_pos_iff (x : V → ℝ) : 0 < W Q x ↔ x ≠ 0 := by
  exact ⟨fun h hz => h.ne' ((W_eq_zero_iff Q hq x).mpr hz),
    fun h => lt_of_le_of_ne (W_nonneg Q hq x)
      (fun hz => h ((W_eq_zero_iff Q hq x).mp hz.symm))⟩

theorem W_smul (c : ℝ) (x : V → ℝ) : W Q (c • x) = |c| * W Q x := by
  have he : Width.thetaValues Q (fun i => |(c • x) i|) =
      (fun r : ℝ => |c| * r) '' Width.thetaValues Q (fun i => |x i|) := by
    ext r
    constructor
    · rintro ⟨d,h,v,hh,hv,ho,rfl⟩
      refine ⟨_,⟨d,h,v,hh,hv,ho,rfl⟩,?_⟩
      simp [Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum, mul_assoc]
    · rintro ⟨_,⟨d,h,v,hh,hv,ho,rfl⟩,rfl⟩
      exact ⟨d,h,v,hh,hv,ho,by
        simp [Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum, mul_assoc]⟩
  have hlu := (weightedTheta_isLUB Q hq (fun i => |x i|) (fun i => abs_nonneg _)).mul_left
    (abs_nonneg c)
  rw [← he] at hlu
  exact (weightedTheta_isLUB Q hq _ (fun i => abs_nonneg _)).unique hlu

theorem W_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (x : V → ℝ) : W Q (c • x) = c * W Q x := by
  rw [W_smul Q hq, abs_of_nonneg hc]

theorem W_sub_le_sum_abs (x y : V → ℝ) : W Q x - W Q y ≤ ∑ i, |x i - y i| := by
  rw [sub_le_iff_le_add, add_comm]
  apply csSup_le (Width.thetaValues_nonempty Q hq _)
  rintro _ ⟨d,h,v,hh,hv,ho,rfl⟩
  have hval := le_weightedTheta_of_witness Q (fun i => |y i|) (fun i => abs_nonneg _)
    h v hh hv ho
  calc
    _ ≤ ∑ i, (|y i| * (h ⬝ᵥ v i)^2 + |x i - y i|) := by
      apply Finset.sum_le_sum
      intro i _
      have hab : |x i| ≤ |y i| + |x i - y i| := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using abs_add_le (y i) (x i - y i)
      exact (mul_le_mul_of_nonneg_right hab (sq_nonneg _)).trans (by
        rw [add_mul]
        gcongr
        simpa using mul_le_mul_of_nonneg_left (overlap_sq_le_one h (v i) hh (hv i))
          (abs_nonneg (x i - y i)))
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hval le_rfl

theorem W_lipschitz : LipschitzWith (Fintype.card V) (W Q) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have habs : |W Q x - W Q y| ≤ ∑ i, |x i - y i| := by
    rw [abs_sub_le_iff]
    exact ⟨W_sub_le_sum_abs Q hq x y, by simpa only [abs_sub_comm] using W_sub_le_sum_abs Q hq y x⟩
  apply habs.trans
  rw [dist_eq_norm]
  simpa [Real.norm_eq_abs, nsmul_eq_mul] using (Pi.sum_norm_apply_le_norm (x - y))

theorem W_continuous : Continuous (W Q) := (W_lipschitz Q hq).continuous

theorem positiveUnit_compact : IsCompact (positiveUnit Q) := by
  have he : positiveUnit Q = Set.Icc (0 : V → ℝ) 1 ∩ {x | W Q x = 1} := by
    ext x
    change (0 ≤ x ∧ W Q x = 1) ↔ (0 ≤ x ∧ x ≤ 1) ∧ W Q x = 1
    refine ⟨fun ⟨hx, hw⟩ => ⟨⟨hx,fun i => ?_⟩,hw⟩, fun ⟨⟨hx,_⟩, hw⟩ => ⟨hx,hw⟩⟩
    simpa [hw, abs_of_nonneg (hx i)] using abs_apply_le_W Q hq x i
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq (W_continuous Q hq) continuous_const)

theorem coordinate_mem_positiveUnit [DecidableEq V] (i : V) :
    (Pi.single i (1 : ℝ)) ∈ positiveUnit Q := by
  let x : V → ℝ := Pi.single i 1
  have hx : 0 ≤ x := by intro j; by_cases h : j = i <;> simp [x, h]
  have hl : 1 ≤ W Q x := by simpa [x] using abs_apply_le_W Q hq x i
  have hu : W Q x ≤ 1 := by
    have hu' := W_le_sum_abs Q hq x
    simp only [show ∀ j, |x j| = x j from fun j => abs_of_nonneg (hx j)] at hu'
    simpa [x, Pi.single_apply] using hu'
  exact ⟨hx,le_antisymm hu hl⟩

theorem positiveUnit_nonempty [Nonempty V] : (positiveUnit Q).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty V›
  exact ⟨_,coordinate_mem_positiveUnit Q hq i⟩

end ThetaGauge

#print axioms ThetaGauge.W_pos_iff
#print axioms ThetaGauge.W_smul_nonneg
#print axioms ThetaGauge.W_continuous
#print axioms ThetaGauge.positiveUnit_compact
