import KernelBound.PositiveMatrices
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

namespace Journal.KernelBound

open scoped BigOperators
open Matrix

variable {I : Type*} [Fintype I]

/-- The sum on strict conflicting ordered pairs. Diagonal terms are excluded. -/
noncomputable def conflictMass (conflict : I → I → Prop) (G : Matrix I I ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ j, if i ≠ j ∧ conflict i j then G i j else 0

theorem conflictMass_nonneg (conflict : I → I → Prop) (G : Matrix I I ℝ)
    (hG : ∀ i j, 0 ≤ G i j) : 0 ≤ conflictMass conflict G := by
  classical
  unfold conflictMass
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by split <;> simp [hG]))

/-- Entrywise pairing of two positive semidefinite real kernels. -/
theorem pairing_nonneg {A B : Matrix I I ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ∑ i, ∑ j, A i j * B i j := by
  classical
  simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply] using
    trace_mul_nonneg hA hB.transpose

/-- The two comparisons of the centered cap kernel with a nonnegative Gram matrix. -/
theorem kernel_sandwich (L G : Matrix I I ℝ) (conflict : I → I → Prop) (F Δ : ℝ)
    (hcenter : (Matrix.of fun i j => L i j - F ^ 2).PosSemidef) (hG : G.PosSemidef)
    (hentry : ∀ i j, 0 ≤ G i j) (hdiag : ∀ i, L i i = F)
    (hcap : ∀ i j, L i j ≤ F) (hsep : ∀ i j, i ≠ j → ¬ conflict i j → L i j ≤ Δ) :
    (F ^ 2 - Δ) * (∑ i, ∑ j, G i j) ≤ (∑ i, ∑ j, (L i j - Δ) * G i j) ∧
      (∑ i, ∑ j, (L i j - Δ) * G i j) ≤
        (F - Δ) * (∑ i, G i i) + (F - Δ) * conflictMass conflict G := by
  classical
  constructor
  · have h := pairing_nonneg hcenter hG
    simp only [Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h ⊢
    linarith
  · have hi (i j : I) : (L i j - Δ) * G i j ≤
        (F - Δ) * (if i = j then G i j else 0) +
        (F - Δ) * (if i ≠ j ∧ conflict i j then G i j else 0) := by
      by_cases hij : i = j
      · subst j
        simp [hdiag]
      · by_cases hc : conflict i j
        · simpa [hij, hc] using mul_le_mul_of_nonneg_right (sub_le_sub_right (hcap i j) Δ) (hentry i j)
        · simpa [hij, hc] using mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (hsep i j hij hc)) (hentry i j)
    have hz := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hi i j))
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, conflictMass] using hz

/-- A quantitative form of the positive-root step. Working before division by the
    reference trace also covers the zero-trace case. -/
theorem mass_le_of_quadratic {M C ε f₀ f₁ : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ ε) (hf₀ : 0 < f₀) (hf₁ : 0 ≤ f₁)
    (h : f₀ * M ^ 2 ≤ C * (f₁ * M + f₁ * ε)) :
    M ≤ C * (f₁ / f₀) + Real.sqrt (C * (f₁ / f₀) * ε) := by
  let a := C * (f₁ / f₀)
  have ha : 0 ≤ a := mul_nonneg hC (div_nonneg hf₁ hf₀.le)
  have ha₀ : a * f₀ = C * f₁ := by rw [mul_assoc, div_mul_cancel₀ f₁ hf₀.ne']
  have hm : M ^ 2 ≤ a * M + a * ε := by
    apply (le_of_mul_le_mul_right ?_ hf₀)
    calc
      M ^ 2 * f₀ = f₀ * M ^ 2 := mul_comm _ _
      _ ≤ C * (f₁ * M + f₁ * ε) := h
      _ = (a * M + a * ε) * f₀ := by
        calc
          _ = (C * f₁) * M + (C * f₁) * ε := by ring
          _ = _ := by rw [← ha₀]; ring
  change M ≤ a + Real.sqrt (a * ε)
  by_contra hn
  have hd : Real.sqrt (a * ε) < M - a := by linarith [lt_of_not_ge hn]
  have hsq := pow_lt_pow_left₀ hd (Real.sqrt_nonneg (a * ε)) (by decide : (2 : ℕ) ≠ 0)
  rw [Real.sq_sqrt (mul_nonneg ha he)] at hsq
  have hd0 : 0 ≤ M - a := (Real.sqrt_nonneg _).trans hd.le
  have hmul : (M - a) ^ 2 ≤ M * (M - a) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ ha) hd0
  nlinarith

/-- The cap ratio is strictly below the fractional coefficient precisely when
    the area gain beats the overlap loss in the cross-multiplied formula. -/
theorem capRatio_lt_fractional {F Δ f : ℝ} (hf : 0 < f) (h₀ : 0 < F ^ 2 - Δ)
    (hgain : Δ * (1 - f) < F * (F - f)) : (F - Δ) / (F ^ 2 - Δ) < f⁻¹ := by
  rw [← one_div, div_lt_div_iff₀ h₀ hf]
  nlinarith

end Journal.KernelBound

#print axioms Journal.KernelBound.kernel_sandwich
#print axioms Journal.KernelBound.mass_le_of_quadratic
#print axioms Journal.KernelBound.capRatio_lt_fractional
