import Quantum.Model
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators ComplexConjugate Matrix
open Matrix

namespace Quantum

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def pull (Q : Sq ι) : Sq ι →ₗ[ℂ] Sq ι where
  toFun D := Qᴴ * D * Q
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

def congrGraph (Q : Sq ι) (S : Submodule ℂ (Sq ι)) : Submodule ℂ (Sq ι) :=
  S.map (pull Q)

theorem mem_perp_congrGraph {Q A : Sq ι} {S : Submodule ℂ (Sq ι)} :
    A ∈ perp (congrGraph Q S) ↔ Q * A * Qᴴ ∈ perp S := by
  constructor
  · intro h D hD
    rw [hs_congruence]
    exact h _ ⟨D, hD, rfl⟩
  · rintro h D ⟨B, hB, rfl⟩
    exact (hs_congruence B A Q).symm.trans (h B hB)

theorem mem_perp_power_congrGraph [Fintype κ] [DecidableEq κ]
    {Q : Sq ι} {A : Sq (κ → ι)} {S : Submodule ℂ (Sq ι)} :
    A ∈ perp (power (κ := κ) (congrGraph Q S)) ↔
      tensor (fun _ : κ => Q) * A * (tensor (fun _ : κ => Q))ᴴ ∈ perp (power S) := by
  simp only [mem_perp_power]
  constructor
  · intro h D
    rw [hs_congruence, tensor_adjoint, tensor_mul, tensor_mul]
    exact h (fun k => ⟨pull Q (D k), ⟨D k, (D k).property, rfl⟩⟩)
  · intro h D
    have hpre (k : κ) : ∃ B : S, pull Q B = (D k : Sq ι) := by
      obtain ⟨B, hB, he⟩ := (D k).property
      exact ⟨⟨B, hB⟩, he⟩
    choose B hB using hpre
    have hh := h B
    rw [hs_congruence, tensor_adjoint, tensor_mul, tensor_mul] at hh
    change hs (tensor fun k => pull Q (B k)) A = 0 at hh
    simpa only [← hB] using hh

theorem tensor_inverse [Fintype κ] [DecidableEq κ] {P Q : Sq ι} (h : P * Q = 1) :
    tensor (fun _ : κ => P) * tensor (fun _ : κ => Q) = 1 := by
  rw [tensor_mul]
  simp [h]

theorem no_outer_perp_congr_power [Fintype κ] [DecidableEq κ]
    {P Q : Sq ι} (hPQ : P * Q = 1) {x y : (κ → ι) → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    outer x y ∉ perp (power (κ := κ) (congrGraph Q (graphZero ι))) := by
  intro h
  rw [mem_perp_power_congrGraph, outer_congruence] at h
  have hne (v : (κ → ι) → ℂ) (hv : v ≠ 0) :
      tensor (fun _ : κ => Q) *ᵥ v ≠ 0 := by
    intro hz
    apply hv
    have he := congrArg (fun w => tensor (fun _ : κ => P) *ᵥ w) hz
    simpa [mulVec_mulVec, tensor_inverse hPQ] using he
  exact no_outer_perp_power_zero (hne x hx) (hne y hy) h

section Family

variable {d : ℕ} [NeZero d]

/-- The normalized e₀ coefficient in each of the nonzero-index columns. -/
noncomputable def scale (ε : ℝ) : ℂ := ((Real.sqrt (1 + ε ^ 2))⁻¹ : ℝ)

theorem scale_nonzero (ε : ℝ) : scale ε ≠ 0 := by
  have h : 0 < Real.sqrt (1 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  simp [scale, h.ne']

noncomputable def Ddiag (ε : ℝ) (j : Fin d) : ℂ :=
  if j = 0 then 1 else (ε : ℂ) * scale ε

noncomputable def shear (ε : ℝ) : Sq (Fin d) :=
  fun i j => if i = 0 ∧ j ≠ 0 then (ε : ℂ)⁻¹ else 0

/-- The columns are the e₀ and (e₀ + εeⱼ)/√(1+ε²) used in manuscript 114. -/
noncomputable def columns (ε : ℝ) : Sq (Fin d) :=
  (1 + shear ε) * diagonal (Ddiag ε)

theorem shear_sq (ε : ℝ) : shear (d := d) ε * shear ε = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k = 0 <;> simp [shear, h]

theorem columns_isUnit {ε : ℝ} (hε : ε ≠ 0) : IsUnit (columns (d := d) ε) := by
  unfold columns
  apply IsUnit.mul
  · exact isUnit_iff_exists_inv.mpr ⟨1 - shear ε, by
      simp [Matrix.add_mul, Matrix.mul_sub, shear_sq]⟩
  · apply Matrix.isUnit_diagonal.mpr
    exact isUnit_iff_exists_inv.mpr ⟨fun j => (Ddiag ε j)⁻¹, by
      funext j
      change Ddiag ε j * (Ddiag ε j)⁻¹ = 1
      apply mul_inv_cancel₀
      have hn : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
      by_cases h : j = 0 <;> simp [Ddiag, h, hn, scale_nonzero]⟩

theorem columns_apply {ε : ℝ} (hε : ε ≠ 0) (i j : Fin d) :
    columns ε i j =
      if j = 0 then (if i = 0 then 1 else 0)
      else if i = 0 then scale ε else if i = j then (ε : ℂ) * scale ε else 0 := by
  rw [columns, mul_diagonal, Matrix.add_apply]
  by_cases hj : j = 0
  · subst j
    simp [Ddiag, shear, Matrix.one_apply]
  · by_cases hi : i = 0
    · subst i
      have h₀ : (0 : Fin d) ≠ j := Ne.symm hj
      have h₁ : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
      simp [Ddiag, shear, hj, h₀, h₁]
    · simp [Ddiag, shear, Matrix.one_apply, hj, hi]

noncomputable def graphNear (d : ℕ) [NeZero d] (ε : ℝ) : Submodule ℂ (Sq (Fin d)) :=
  congrGraph (columns ε)⁻¹ (graphZero (Fin d))

theorem no_outer_perp_near [Fintype κ] [DecidableEq κ] {ε : ℝ} (hε : ε ≠ 0)
    {x y : (κ → Fin d) → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    outer x y ∉ perp (power (κ := κ) (graphNear d ε)) :=
  no_outer_perp_congr_power (mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (columns_isUnit hε)))
    hx hy

end Family

end Quantum

#print axioms Quantum.no_outer_perp_near
