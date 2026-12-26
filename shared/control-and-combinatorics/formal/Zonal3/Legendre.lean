import Zonal3.Kernels
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Journal.Zonal3

open scoped InnerProductSpace RealInnerProductSpace BigOperators
open Submodule

private abbrev Space4 := EuclideanSpace ℝ (Fin 4)
private abbrev Space3 := EuclideanSpace ℝ (Fin 3)

private def coordinates (p : Space3) : Triple := (p 0, p 1, p 2)

private theorem coordinates_dot (p q : Space3) : dot (coordinates p) (coordinates q) = ⟪p, q⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change dot (coordinates p) (coordinates q) = ∑ j : Fin 3, q j * p j
  simp [dot, coordinates, Fin.sum_univ_succ, mul_comm, add_assoc]

private noncomputable def anchorProjection (a p : Space4) (ha : ‖a‖ = 1) :
    (ℝ ∙ a)ᗮ := by
  refine ⟨p - ⟪a, p⟫ • a, ?_⟩
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, ha, one_pow, mul_one, sub_self]

private theorem anchorProjection_inner (a p q : Space4) (ha : ‖a‖ = 1) :
    ⟪anchorProjection a p ha, anchorProjection a q ha⟫ = ⟪p, q⟫ - ⟪a, p⟫ * ⟪a, q⟫ := by
  rw [Submodule.coe_inner]
  change ⟪p - ⟪a, p⟫ • a, q - ⟪a, q⟫ • a⟫ = _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ha, one_pow, mul_one, real_inner_comm p a]
  ring

/-- The residual Gram matrix after projecting away one unit anchor has a real
three-dimensional realization. No normalization of the projected vectors is needed. -/
theorem exists_anchorCoordinates {I : Type*} (a : Space4) (ha : ‖a‖ = 1) (x : I → Space4) :
    ∃ p : I → Triple, ∀ j l, dot (p j) (p l) = ⟪x j, x l⟫ - ⟪a, x j⟫ * ⟪a, x l⟫ := by
  have hne : a ≠ 0 := by intro h; simp [h] at ha
  let _ : Fact (Module.finrank ℝ Space4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let B := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3 hne
  refine ⟨fun j => coordinates (B.repr (anchorProjection a (x j) ha)), ?_⟩
  intro j l
  rw [coordinates_dot, LinearIsometryEquiv.inner_map_map, anchorProjection_inner]

/-- The anchored three point kernel is positive semidefinite in every degree
used by the low-degree SDP certificate. -/
theorem leg_nonneg (k : ℕ) (hk : k ≤ 4) (x : Fin 25 → EuclideanSpace ℝ (Fin 4))
    (hu : ∀ i, ‖x i‖ = 1) (i : Fin 25) (b : Fin 25 → ℝ) :
    0 ≤ ∑ j, ∑ l, b j * b l * leg k ⟪x i, x j⟫_ℝ ⟪x i, x l⟫_ℝ ⟪x j, x l⟫_ℝ := by
  obtain ⟨p, hp⟩ := exists_anchorCoordinates (x i) (hu i) x
  have hdiag (j : Fin 25) : dot (p j) (p j) = 1 - ⟪x i, x j⟫_ℝ ^ 2 := by
    rw [hp j j, real_inner_self_eq_norm_sq, hu j, one_pow, pow_two]
  have heq (j l : Fin 25) :
      legPolynomial k (dot (p j) (p l)) (dot (p j) (p j) * dot (p l) (p l)) =
        leg k ⟪x i, x j⟫_ℝ ⟪x i, x l⟫_ℝ ⟪x j, x l⟫_ℝ := by
    unfold leg
    rw [hdiag j, hdiag l, hp j l]
  simpa only [heq] using legPolynomial_nonneg k hk p b

end Journal.Zonal3
