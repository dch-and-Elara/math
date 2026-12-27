import Network.SourceCover
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace Network.Cantor
open Set MeasureTheory

abbrev Bits := Stream 2
noncomputable def point (r : ℝ) (x : Bits) := (1-r) * digitValue r x
noncomputable def carrier (r : ℝ) : Set ℝ := range (point r)

variable {r : ℝ}

theorem continuous_point (hr : 0 < r) (hu : r < 1) : Continuous (point r) := by
  apply continuous_const.mul
  apply continuous_tsum (f := fun n (x : Bits) => (x n : ℝ) * r^n) _
    (summable_geometric_of_lt_one hr.le hu)
  · intro n x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (pow_pos hr _).le
      (by exact_mod_cast (show (x n).val ≤ 1 by omega))
  · intro n
    exact ((continuous_of_discreteTopology (f := fun i : Fin 2 => (i : ℝ))).comp
      (continuous_apply n)).mul continuous_const

theorem compact (hr : 0 < r) (hu : r < 1) : IsCompact (carrier r) :=
  isCompact_range (continuous_point hr hu)

theorem point_bounds (hr : 0 < r) (hu : r < 1) (x : Bits) : point r x ∈ Icc (0 : ℝ) 1 := by
  have hd := sub_pos.mpr hu
  have h : digitValue r x ≤ (1-r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr.le hu]
    exact (digit_summable hr.le hu x).tsum_le_tsum (fun i =>
      mul_le_of_le_one_left (pow_pos hr _).le (by exact_mod_cast
        (show (x i).val ≤ 1 by omega))) (summable_geometric_of_lt_one hr.le hu)
  exact ⟨mul_nonneg hd.le (tsum_nonneg fun _ => by positivity),
    (mul_le_mul_of_nonneg_left h hd.le).trans_eq (mul_inv_cancel₀ hd.ne')⟩

def tail (x : Bits) : Bits := fun i => x (i+1)

theorem point_step (hr : 0 < r) (hu : r < 1) (x : Bits) :
    point r x = (1-r)*(x 0 : ℝ) + r*point r (tail x) := by
  unfold point digitValue
  rw [(digit_summable hr.le hu x).tsum_eq_zero_add]
  simp only [pow_zero,mul_one,pow_succ,← mul_assoc,tsum_mul_right,tail]
  ring

theorem point_prefix (hr : 0 < r) (hu : r < 1) {j : ℕ} {x y : Bits} (he : SamePrefix x y j) :
    dist (point r x) (point r y) ≤ r^j := by
  induction j generalizing x y with
  | zero =>
    obtain ⟨a,b⟩ := point_bounds hr hu x
    obtain ⟨c,d⟩ := point_bounds hr hu y
    rw [pow_zero,Real.dist_eq,abs_le]
    constructor <;> linarith
  | succ j ih =>
    rw [point_step hr hu x,point_step hr hu y,he 0 (Nat.succ_pos _),dist_add_left,Real.dist_eq,
      ← mul_sub,abs_mul,abs_of_pos hr,← Real.dist_eq,pow_succ',mul_le_mul_iff_right₀ hr]
    exact ih (fun i hi => he _ (Nat.succ_lt_succ hi))

theorem point_gap (hr : 0 < r) (hu : r < 1/2) {j : ℕ} {x y : Bits} (he : x j ≠ y j) :
    (1-2*r)*r^j ≤ dist (point r x) (point r y) := by
  have hr' : r < 1 := by linarith
  have h0 {x y : Bits} (h : x 0 ≠ y 0) : 1 - 2*r ≤ dist (point r x) (point r y) := by
    have hx := point_bounds hr hr' (tail x)
    have hy := point_bounds hr hr' (tail y)
    rw [point_step hr hr' x,point_step hr hr' y,Real.dist_eq]
    have hne : (x 0).val ≠ (y 0).val := fun e => h (Fin.ext e)
    have hh : (x 0).val = 0 ∧ (y 0).val = 1 ∨ (x 0).val = 1 ∧ (y 0).val = 0 := by omega
    rcases hh with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply le_trans _ (neg_le_abs _)
      rw [ha,hb,Nat.cast_zero,Nat.cast_one]
      nlinarith [hx.2,hy.1]
    · apply le_trans _ (le_abs_self _)
      rw [ha,hb,Nat.cast_zero,Nat.cast_one]
      nlinarith [hx.1,hy.2]
  induction j generalizing x y with
  | zero => simpa using h0 he
  | succ j ih =>
    by_cases h : x 0 = y 0
    · rw [point_step hr hr' x,point_step hr hr' y,h,dist_add_left,Real.dist_eq,
        ← mul_sub,abs_mul,abs_of_pos hr,← Real.dist_eq,pow_succ',mul_left_comm,
        mul_le_mul_iff_right₀ hr]
      exact ih (x := tail x) (y := tail y) he
    · exact (mul_le_of_le_one_right (by linarith) (pow_le_one₀ hr.le hr'.le)).trans (h0 h)

theorem injective_point (hr : 0 < r) (hu : r < 1/2) : Function.Injective (point r) := by
  intro x y h
  funext j
  by_contra he
  have hh := point_gap hr hu he
  rw [h,dist_self] at hh
  exact (mul_pos (by linarith : 0 < 1 - 2*r) (pow_pos hr _)).not_ge hh

noncomputable def digits (hr : 0 < r) (hu : r < 1/2) : SourceDigits (carrier r) 2 r where
  tag := Function.invFun (point r)
  c := 1-2*r
  C := 1
  c_pos := by linarith
  C_nonneg := zero_le_one
  upper := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ j he
    rw [Function.leftInverse_invFun (injective_point hr hu) x,
      Function.leftInverse_invFun (injective_point hr hu) y] at he
    rw [one_mul]
    exact point_prefix hr (by linarith) he
  lower := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ j he
    rw [Function.leftInverse_invFun (injective_point hr hu) x,
      Function.leftInverse_invFun (injective_point hr hu) y] at he
    exact point_gap hr hu he

noncomputable def tree (hr : 0 < r) (hu : r < 1/2) : SeparatedPartitions (carrier r) :=
  (digits hr hu).partitions (by decide) (compact hr (by linarith)).measurableSet hr (by linarith)

theorem tree_label (hr : 0 < r) (hu : r < 1/2) (x : Bits) (j : ℕ) :
    (tree hr hu).label j (point r x) = SourceDigits.prefixEquiv 2 j (fun i => x i.val) := by
  have hx : point r x ∈ carrier r := mem_range_self _
  simp only [tree,SourceDigits.partitions,ite_eq_left hx,SourceDigits.prefixLabel,digits,
    Function.leftInverse_invFun (injective_point hr hu) x]

#print axioms Network.Cantor.tree_label

end Network.Cantor
