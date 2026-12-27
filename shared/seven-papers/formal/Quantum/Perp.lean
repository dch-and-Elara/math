import Quantum.Model
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix
set_option linter.unusedSectionVars false

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def flatten : Sq ι ≃ₗ[ℂ] EuclideanSpace ℂ (ι × ι) where
  toFun A := WithLp.toLp 2 (fun p => A p.1 p.2)
  invFun v := fun i j => v (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem inner_flatten (A B : Sq ι) :
    ⟪flatten A, flatten B⟫_ℂ = hs A B := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ p : ι × ι, B p.1 p.2 * conj (A p.1 p.2)) = hs A B
  simp [Fintype.sum_prod_type, hs, mul_comm]

private theorem map_perp (S : Submodule ℂ (Sq ι)) :
    (perp S).map flatten.toLinearMap = (S.map flatten.toLinearMap)ᗮ := by
  ext v
  obtain ⟨A,rfl⟩ := flatten.surjective v
  rw [Submodule.mem_map_equiv, Submodule.mem_orthogonal]
  simp only [LinearEquiv.symm_apply_apply, mem_perp]
  constructor
  · rintro h _ ⟨D,hD,rfl⟩
    exact (inner_flatten D A).trans (h D hD)
  · intro h D hD
    rw [← inner_flatten]
    exact h _ ⟨D,hD,rfl⟩

@[simp] theorem perp_perp (S : Submodule ℂ (Sq ι)) : perp (perp S) = S := by
  apply Submodule.map_injective_of_injective (f := flatten.toLinearMap) flatten.injective
  rw [map_perp, map_perp, Submodule.orthogonal_orthogonal]

theorem perp_sup (S T : Submodule ℂ (Sq ι)) : perp (S ⊔ T) = perp S ⊓ perp T := by
  ext A
  simp only [Submodule.mem_inf, mem_perp]
  constructor
  · exact fun h => ⟨fun D hD => h D ((le_sup_left : S ≤ S ⊔ T) hD),
      fun D hD => h D ((le_sup_right : T ≤ S ⊔ T) hD)⟩
  · rintro ⟨hS,hT⟩ D hD
    obtain ⟨B,hB,C,hC,rfl⟩ := Submodule.mem_sup.mp hD
    have h : hs B A + hs C A = 0 := by rw [hS B hB, hT C hC, add_zero]
    simpa [hs, add_mul, Finset.sum_add_distrib] using h

def OperatorSystem (S : Submodule ℂ (Sq ι)) : Prop :=
  (1 : Sq ι) ∈ S ∧ ∀ A ∈ S, Aᴴ ∈ S

theorem hs_adjoint (A B : Sq ι) : hs A Bᴴ = conj (hs Aᴴ B) := by
  simp only [hs, Matrix.conjTranspose_apply, map_sum, map_mul]
  rw [Finset.sum_comm]
  simp

theorem operatorSystem_perp {W : Submodule ℂ (Sq ι)}
    (ht : ∀ A ∈ W, Matrix.trace A = 0) (hh : ∀ A ∈ W, Aᴴ ∈ W) :
    OperatorSystem (perp W) := by
  constructor
  · intro A hA
    rw [hs_eq_trace, mul_one, Matrix.trace_conjTranspose, ht A hA, star_zero]
  · intro B hB A hA
    rw [hs_adjoint, hB _ (hh A hA), map_zero]

end Quantum
