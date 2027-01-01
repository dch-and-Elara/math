import Wild.AllRanks
import Weights.MatrixInput

/-! The two signed inequalities and the change-of-basis identity in the manuscript. -/
open Module LinearMap Wild Wild.Inseparable
noncomputable section
namespace Paper12

/-- Equation (2), with the stabilizer of the attainable list sums. -/
theorem basis_sum_bound {E J k G : Type*} [Finite E] [Finite J] [Field k] [AddCommGroup G]
    (A : Matrix J E k) (W : E → Set G)
    (hf : ∀ e, (W e).Finite) (hn : ∀ e, (W e).Nonempty) :
    let S := Journal.Weights.matrixBasisSums A.col W
    let H := Journal.Weights.periods S
    (Nat.card H : ℤ) * (1 - (Journal.Weights.columnRank A.col : ℤ) +
      (Journal.Weights.matrixFibreRankSum A.col
       (Journal.Weights.projectedLists (QuotientAddGroup.mk' H) W) : ℤ)) ≤ (S.ncard : ℤ) :=
  (Journal.Weights.matrixWeightBound_iff _ _).mp
    (Journal.Weights.schrijverSeymour_matrix_all_fields A W hf hn)

/-- Equation (3), with subtraction in the integers. -/
theorem determinant_bound {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {r : ℕ} (hr : 0 < r) (V : Submodule K (Fin r → L)) :
    let D := determinants V
    let F := scalars L D
    let W := Submodule.span F (V : Set (Fin r → L))
    (finrank K (W.restrictScalars K) : ℤ) - ((r : ℤ) - 1) * (finrank K F : ℤ)
      ≤ (finrank K D : ℤ) := by
  intro D F W
  have h : finrank K (W.restrictScalars K) + finrank K F ≤ finrank K D + r * finrank K F :=
    Wild.stability V hr
  have h' : (finrank K (W.restrictScalars K) : ℤ) + finrank K F ≤
      (finrank K D : ℤ) + r * (finrank K F : ℤ) := by exact_mod_cast h
  rw [sub_mul, one_mul]
  omega

/-- Section 1.3. Changing basis scales the hyperplane, while independent coordinate choices give the whole field. -/
theorem strict_enlargement (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ)
    (e : (Fin (2+n) → RF p) ≃ₗ[RF p] (Fin (2+n) → RF p)) :
    let U := changeBasis (tower (dt p) n) e
    determinants U =
      (range (dt p).toLinearMap).map ((LinearEquiv.det e : RF p) •
      (LinearMap.id : RF p →ₗ[Base p] RF p)) ∧
    determinants U < determinants (independentBox U) ∧
    determinants (independentBox U) = ⊤ := by
  intro U
  obtain ⟨_, hd, _, _, he, _, _, _, hall⟩ := all_ranks p hp n
  obtain ⟨hc, _, ht, _⟩ := hall e
  refine ⟨?_,?_,ht⟩
  · unfold U
    rw [det_space_change,he]
  · change determinants (independentBox U) = ⊤ at ht
    change finrank (Base p) (determinants U) + 1 = p at hc
    rw [ht]
    apply lt_top_iff_ne_top.mpr
    intro hh
    rw [hh,finrank_top,hd] at hc
    omega

end Paper12
