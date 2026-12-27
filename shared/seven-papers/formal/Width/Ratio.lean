import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix

namespace Width

variable {I : Type*} [Fintype I]

/-- Coordinate ratio bounds without division, including zero coordinates. -/
def InRatioInterval (x y : I → ℝ) (l u : ℝ) : Prop :=
  ∀ i, l * y i ≤ x i ∧ x i ≤ u * y i

theorem mulVec_ratio_interval {B : Matrix I I ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {x y : I → ℝ} {l u : ℝ} (h : InRatioInterval x y l u) :
    InRatioInterval (B *ᵥ x) (B *ᵥ y) l u := by
  intro i
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro j _
    calc
      l * (B i j * y j) = B i j * (l * y j) := by ring
      _ ≤ B i j * x j := mul_le_mul_of_nonneg_left (h j).1 (hB i j)
  · apply Finset.sum_le_sum
    intro j _
    calc
      B i j * x j ≤ B i j * (u * y j) := mul_le_mul_of_nonneg_left (h j).2 (hB i j)
      _ = u * (B i j * y j) := by ring

/-- A common positive column improves both sides of the ratio interval.
    The column's uniform share is measured separately in each output row. -/
theorem mulVec_common_column {B : Matrix I I ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {x y : I → ℝ} {l u c r : ℝ} (h : InRatioInterval x y l u)
    (j : I) (hj : x j = r * y j) (hrl : l ≤ r) (hru : r ≤ u)
    (hc : ∀ i, c * (B *ᵥ y) i ≤ B i j * y j) :
    InRatioInterval (B *ᵥ x) (B *ᵥ y) (c*r+(1-c)*l) (c*r+(1-c)*u) := by
  classical
  intro i
  have hlow : B i j * (x j - l * y j) ≤ (B *ᵥ x) i - l * (B *ᵥ y) i := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      B i j * (x j - l * y j) = B i j * x j - l * (B i j * y j) := by ring
      _ ≤ _ := Finset.single_le_sum (f := fun v => B i v * x v - l * (B i v * y v))
        (fun v _ => by
          have hv := mul_le_mul_of_nonneg_left (h v).1 (hB i v)
          nlinarith only [hv]) (Finset.mem_univ j)
  have hhigh : B i j * (u * y j - x j) ≤ u * (B *ᵥ y) i - (B *ᵥ x) i := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      B i j * (u * y j - x j) = u * (B i j * y j) - B i j * x j := by ring
      _ ≤ _ := Finset.single_le_sum (f := fun v => u * (B i v * y v) - B i v * x v)
        (fun v _ => by
          have hv := mul_le_mul_of_nonneg_left (h v).2 (hB i v)
          nlinarith only [hv]) (Finset.mem_univ j)
  have hc₁ := mul_le_mul_of_nonneg_left (hc i) (sub_nonneg.mpr hrl)
  have hc₂ := mul_le_mul_of_nonneg_left (hc i) (sub_nonneg.mpr hru)
  rw [hj] at hlow hhigh
  constructor <;> nlinarith only [hlow, hhigh, hc₁, hc₂]

theorem common_column_interval_width (l u c r : ℝ) :
    (c*r+(1-c)*u) - (c*r+(1-c)*l) = (1-c)*(u-l) := by ring

end Width

