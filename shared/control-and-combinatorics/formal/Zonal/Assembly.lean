import ThreePoint.Operations
import ThreePoint.Forms
import Zonal.UltraNonneg
import Zonal3.Kernels
import Zonal3.Legendre

namespace Journal.Zonal

open scoped InnerProductSpace BigOperators
open Journal.Packed Journal.Packed.Poly Journal.Zonal3

/-- The four nonconstant ultraspherical terms in ThreePoint.pForm. -/
noncomputable def P4 (a b c d : ℤ) (u : ℝ) : ℝ :=
  (a : ℝ) * ultra 1 u + (b : ℝ) * ultra 2 u +
    (c : ℝ) * ultra 3 u + (d : ℝ) * ultra 4 u

theorem p_nonneg (a b c d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (x : Fin 25 → EuclideanSpace ℝ (Fin 4)) (hu : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j, P4 a b c d ⟪x i, x j⟫_ℝ := by
  simp only [P4, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_nonneg
    (add_nonneg
      (add_nonneg (mul_nonneg (Int.cast_nonneg ha) (ultra_nonneg 1 (by decide) x hu))
        (mul_nonneg (Int.cast_nonneg hb) (ultra_nonneg 2 (by decide) x hu)))
      (mul_nonneg (Int.cast_nonneg hc) (ultra_nonneg 3 (by decide) x hu)))
    (mul_nonneg (Int.cast_nonneg hd) (ultra_nonneg 4 (by decide) x hu))

private theorem weighted_leg_nonneg_erase (k : ℕ) (hk : k ≤ 4)
    (x : Fin 25 → EuclideanSpace ℝ (Fin 4)) (hu : ∀ j, ‖x j‖ = 1)
    (i : Fin 25) (f : Fin 25 → ℝ) :
    0 ≤ ∑ j ∈ Finset.univ.erase i, ∑ m ∈ Finset.univ.erase i,
      f j * f m * leg k ⟪x i, x j⟫_ℝ ⟪x i, x m⟫_ℝ ⟪x j, x m⟫_ℝ := by
  let s := Finset.univ.erase i
  let b (j : Fin 25) := if j = i then 0 else f j
  let K (j m : Fin 25) := leg k ⟪x i, x j⟫_ℝ ⟪x i, x m⟫_ℝ ⟪x j, x m⟫_ℝ
  have hne (j : Fin 25) (hj : j ∈ s) : j ≠ i := (Finset.mem_erase.mp hj).1
  have heq :
      (∑ j, ∑ m, b j * b m * K j m) = ∑ j ∈ s, ∑ m ∈ s, f j * f m * K j m := by
    calc
      _ = ∑ j ∈ s, ∑ m, b j * b m * K j m := by
        symm
        apply Finset.sum_subset (Finset.subset_univ s)
        intro j _ hj
        have hj' : j = i := by simpa [s] using hj
        simp [b, hj']
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        have hinner : (∑ m ∈ s, b j * b m * K j m) = ∑ m, b j * b m * K j m := by
          apply Finset.sum_subset (Finset.subset_univ s)
          intro m _ hm
          have hm' : m = i := by simpa [s] using hm
          simp [b, hm']
        rw [← hinner]
        apply Finset.sum_congr rfl
        intro m hm
        simp [b, hne j hj, hne m hm]
  rw [← heq]
  exact Journal.Zonal3.leg_nonneg k hk x hu i b

/-- At a fixed anchor, each polynomial product weights the Legendre Gram
inequality on the remaining indices. -/
theorem evalCross_leg_nonneg (k : ℕ) (hk : k ≤ 4) (l : List (List ℤ))
    (x : Fin 25 → EuclideanSpace ℝ (Fin 4)) (hu : ∀ j, ‖x j‖ = 1) (i : Fin 25) :
    0 ≤ ∑ j ∈ Finset.univ.erase i, ∑ m ∈ Finset.univ.erase i,
      evalCross l ⟪x i, x j⟫_ℝ ⟪x i, x m⟫_ℝ *
        leg k ⟪x i, x j⟫_ℝ ⟪x i, x m⟫_ℝ ⟪x j, x m⟫_ℝ := by
  induction l with
  | nil => simp [evalCross]
  | cons p l ih =>
    simp only [evalCross, add_mul, Finset.sum_add_distrib]
    exact add_nonneg
      (weighted_leg_nonneg_erase k hk x hu i (fun j => evalUni p ⟪x i, x j⟫_ℝ)) ih

/-- The degree-zero through degree-four terms in ThreePoint.bForm. -/
noncomputable def B4 (l₀ l₁ l₂ l₃ l₄ : List (List ℤ)) (u v w : ℝ) : ℝ :=
  (6912 * evalCross l₀ u v) * leg 0 u v w +
  (6912 * evalCross l₁ u v) * leg 1 u v w +
  (3456 * evalCross l₂ u v) * leg 2 u v w +
  (3456 * evalCross l₃ u v) * leg 3 u v w +
  (864 * evalCross l₄ u v) * leg 4 u v w

theorem b_nonneg_at (l₀ l₁ l₂ l₃ l₄ : List (List ℤ))
    (x : Fin 25 → EuclideanSpace ℝ (Fin 4)) (hu : ∀ j, ‖x j‖ = 1) (i : Fin 25) :
    0 ≤ ∑ j ∈ Finset.univ.erase i, ∑ m ∈ Finset.univ.erase i,
      B4 l₀ l₁ l₂ l₃ l₄ ⟪x i, x j⟫_ℝ ⟪x i, x m⟫_ℝ ⟪x j, x m⟫_ℝ := by
  simp only [B4, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_nonneg
    (add_nonneg
      (add_nonneg
        (add_nonneg
          (mul_nonneg (by norm_num) (evalCross_leg_nonneg 0 (by decide) l₀ x hu i))
          (mul_nonneg (by norm_num) (evalCross_leg_nonneg 1 (by decide) l₁ x hu i)))
        (mul_nonneg (by norm_num) (evalCross_leg_nonneg 2 (by decide) l₂ x hu i)))
      (mul_nonneg (by norm_num) (evalCross_leg_nonneg 3 (by decide) l₃ x hu i)))
    (mul_nonneg (by norm_num) (evalCross_leg_nonneg 4 (by decide) l₄ x hu i))

theorem b_nonneg (l₀ l₁ l₂ l₃ l₄ : List (List ℤ))
    (x : Fin 25 → EuclideanSpace ℝ (Fin 4)) (hu : ∀ j, ‖x j‖ = 1) :
    0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ Finset.univ.erase i,
      B4 l₀ l₁ l₂ l₃ l₄ ⟪x i, x j⟫_ℝ ⟪x i, x m⟫_ℝ ⟪x j, x m⟫_ℝ :=
  Finset.sum_nonneg (fun i _ => b_nonneg_at l₀ l₁ l₂ l₃ l₄ x hu i)

@[simp] theorem pForm_at (a b c d : ℤ) (x : Poly) (u v w : ℝ) :
    (Journal.ThreePoint.pForm a b c d x).atPoint u v w = P4 a b c d (x.atPoint u v w) := by
  simp [Journal.ThreePoint.pForm, P4, ultra]
  ring

@[simp] theorem bForm_at (l₀ l₁ l₂ l₃ l₄ : List (List ℤ))
    (x y z : Poly) (u v w : ℝ) :
    (Journal.ThreePoint.bForm l₀ l₁ l₂ l₃ l₄ x y z).atPoint u v w =
      B4 l₀ l₁ l₂ l₃ l₄ (x.atPoint u v w) (y.atPoint u v w) (z.atPoint u v w) := by
  simp [Journal.ThreePoint.bForm, B4, leg, legPolynomial]
  ring

#print axioms p_nonneg
#print axioms evalCross_leg_nonneg
#print axioms b_nonneg_at
#print axioms b_nonneg
#print axioms pForm_at
#print axioms bForm_at

end Journal.Zonal
