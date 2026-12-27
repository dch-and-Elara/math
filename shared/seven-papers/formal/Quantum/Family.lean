import Quantum.Congruence
import Quantum.Perp

open scoped BigOperators Matrix ComplexConjugate
open Matrix

namespace Quantum

variable {d : ℕ} [NeZero d] {ε : ℝ}

theorem columns_cancel (hε : ε ≠ 0) :
    columns (d := d) ε * (columns (d := d) ε)⁻¹ = 1 ∧
      (columns (d := d) ε)⁻¹ * columns (d := d) ε = 1 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (columns_isUnit (d := d) hε)
  exact ⟨mul_nonsing_inv _ hu, nonsing_inv_mul _ hu⟩

theorem near_perp_iff (hε : ε ≠ 0) {A : Sq (Fin d)} :
    A ∈ perp (graphNear d ε) ↔ ∃ z : Fin d → ℂ, (∑ i, z i) = 0 ∧
      A = columns ε * diagonal z * (columns ε)ᴴ := by
  let P : Sq (Fin d) := columns ε
  let Q : Sq (Fin d) := P⁻¹
  obtain ⟨hpq,hqp⟩ := columns_cancel (d := d) hε
  have hpq' : Qᴴ * Pᴴ = 1 := by simpa [P,Q] using congrArg conjTranspose hpq
  have hqp' : Pᴴ * Qᴴ = 1 := by simpa [P,Q] using congrArg conjTranspose hqp
  change A ∈ perp (congrGraph Q (graphZero (Fin d))) ↔
    ∃ z : Fin d → ℂ, (∑ i, z i) = 0 ∧ A = P * diagonal z * Pᴴ
  rw [mem_perp_congrGraph, mem_perp_graphZero_iff]
  constructor
  · rintro ⟨hoff,ht⟩
    let z := fun i => (Q * A * Qᴴ) i i
    have he : diagonal z = Q * A * Qᴴ := by
      ext i j
      by_cases h : i = j
      · subst j
        simp [z]
      · rw [diagonal_apply_ne _ h, hoff i j h]
    refine ⟨z, ht, ?_⟩
    calc
      A = (P * Q) * A * (Qᴴ * Pᴴ) := by rw [show P * Q = 1 from hpq, hpq', one_mul, mul_one]
      _ = P * diagonal z * Pᴴ := by simp [he, Matrix.mul_assoc]
  · rintro ⟨z,hz,rfl⟩
    have he : Q * (P * diagonal z * Pᴴ) * Qᴴ = diagonal z := by
      calc
        _ = (Q * P) * diagonal z * (Pᴴ * Qᴴ) := by simp [Matrix.mul_assoc]
        _ = _ := by rw [show Q * P = 1 from hqp, hqp', one_mul, mul_one]
    rw [he, trace_diagonal, hz]
    exact ⟨fun i j h => diagonal_apply_ne _ h, rfl⟩

theorem scale_conj (ε : ℝ) : conj (scale ε) = scale ε := by simp [scale]

theorem scale_sq (ε : ℝ) : scale ε ^ 2 * (1 + (ε : ℂ) ^ 2) = 1 := by
  have hpos : 0 < 1 + ε ^ 2 := by positivity
  have hr : ((Real.sqrt (1 + ε ^ 2))⁻¹) ^ 2 * (1 + ε ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  unfold scale
  exact_mod_cast hr

/-- Entrywise formula for the manuscript's congruence. -/
theorem congr_apply (z : Fin d → ℂ) (i j : Fin d) :
    ((columns (d := d) ε * diagonal z * (columns ε)ᴴ : Sq (Fin d))) i j =
      ∑ k, columns ε i k * z k * conj (columns ε j k) := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, Matrix.conjTranspose_apply]
  rfl

theorem column_sq_sum (hε : ε ≠ 0) (j : Fin d) :
    (∑ i, conj (columns ε i j) * columns ε i j) = 1 := by
  classical
  by_cases hj : j = 0
  · subst j
    simp [columns_apply hε]
  · have he (i : Fin d) :
        conj (columns ε i j) * columns ε i j =
          (if i = 0 then scale ε ^ 2 else 0) +
          (if i = j then (ε : ℂ) ^ 2 * scale ε ^ 2 else 0) := by
      rw [columns_apply hε]
      by_cases h0 : i = 0
      · subst i
        simp [hj, Ne.symm hj, scale_conj, pow_two]
      · by_cases hi : i = j
        · simp [hj, hi, scale_conj]
          ring
        · simp [hj, h0, hi]
    simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    calc
      _ = scale ε ^ 2 * (1 + (ε : ℂ) ^ 2) := by ring
      _ = 1 := scale_sq ε

theorem near_trace_zero (hε : ε ≠ 0) {A : Sq (Fin d)}
    (h : A ∈ perp (graphNear d ε)) : trace A = 0 := by
  obtain ⟨z,hz,rfl⟩ := (near_perp_iff hε).mp h
  simp only [trace, diag, congr_apply]
  rw [Finset.sum_comm]
  have he (k : Fin d) :
      (∑ i, columns ε i k * z k * conj (columns ε i k)) = z k := by
    calc
      _ = z k * ∑ i, conj (columns ε i k) * columns ε i k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [column_sq_sum hε, mul_one]
  simpa only [he] using hz

theorem near_operatorSystem (hε : ε ≠ 0) : OperatorSystem (graphNear d ε) := by
  rw [← perp_perp (graphNear d ε)]
  apply operatorSystem_perp (fun _ => near_trace_zero hε)
  intro A hA
  obtain ⟨z,hz,rfl⟩ := (near_perp_iff hε).mp hA
  refine (near_perp_iff hε).mpr ⟨fun i => conj (z i), ?_, ?_⟩
  · rw [← map_sum, hz, map_zero]
  · simp [diagonal_conjTranspose, Matrix.mul_assoc]
    rfl

end Quantum

#print axioms Quantum.near_operatorSystem
