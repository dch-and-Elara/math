import Quantum.Codes
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped BigOperators InnerProductSpace

namespace Quantum

section Dimension

variable {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
variable [Fintype I] [DecidableEq I]

private noncomputable def sumSubspaces (L : I → Submodule ℂ V) :
    (∀ i, L i) →ₗ[ℂ] V := LinearMap.lsum ℂ (fun i => L i) ℂ (fun i => (L i).subtype)

theorem orthogonal_dimension_sum (L : I → Submodule ℂ V)
    (h : ∀ i j, i ≠ j → L i ⟂ L j) :
    (∑ i, Module.finrank ℂ (L i)) ≤ Module.finrank ℂ V := by
  rw [← Module.finrank_pi_fintype]
  apply LinearMap.finrank_le_finrank_of_injective (f := sumSubspaces L)
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' : (∑ i, (x i : V)) = 0 := by
    simpa [sumSubspaces, LinearMap.mem_ker, LinearMap.sum_apply] using hx
  funext i
  apply Subtype.ext
  have hi := congrArg (fun y : V => ⟪(x i : V), y⟫_ℂ) hx'
  simp only [inner_sum, inner_zero_right] at hi
  rw [Finset.sum_eq_single i] at hi
  · exact inner_self_eq_zero.mp hi
  · exact fun j _ hj => (h j i hj) (x j).property _ (x i).property
  · simp

theorem spanning_dimension_sum (L : I → Submodule ℂ V) (h : ⨆ i, L i = ⊤) :
    Module.finrank ℂ V ≤ ∑ i, Module.finrank ℂ (L i) := by
  rw [← Module.finrank_pi_fintype]
  apply LinearMap.finrank_le_finrank_of_surjective (f := sumSubspaces L)
  apply LinearMap.range_eq_top.mp
  rw [eq_top_iff, ← h]
  apply iSup_le
  intro i v hv
  exact ⟨Pi.single i ⟨v,hv⟩, LinearMap.lsum_piSingle ℂ (fun j => L j) ℂ
    (fun j => (L j).subtype) i ⟨v,hv⟩⟩

end Dimension

variable {R Z M K : Type} [Fintype R] [Fintype Z] [Fintype M]

/-- Rank counting for the row vectors supplied by a rank-one measurement. -/
theorem measurement_rank_bound (r : Z → M → K → EuclideanSpace ℂ R)
    (hR : 0 < Fintype.card R)
    (horth : ∀ z m l, m ≠ l → ∀ j k, ⟪r z m j, r z l k⟫_ℂ = 0)
    (hspan : ∀ m v, (∀ z j, ⟪r z m j, v⟫_ℂ = 0) → v = 0) :
    Fintype.card M ≤ Fintype.card Z := by
  classical
  let L (z : Z) (m : M) := Submodule.span ℂ (Set.range (r z m))
  have hu (z : Z) : (∑ m, Module.finrank ℂ (L z m)) ≤ Fintype.card R := by
    rw [← Module.finrank_pi ℂ, ← (WithLp.linearEquiv 2 ℂ (R → ℂ)).finrank_eq]
    apply orthogonal_dimension_sum
    intro m l h
    rw [Submodule.isOrtho_span]
    rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩
    exact horth z m l h j k
  have hl (m : M) : Fintype.card R ≤ ∑ z, Module.finrank ℂ (L z m) := by
    rw [← Module.finrank_pi ℂ, ← (WithLp.linearEquiv 2 ℂ (R → ℂ)).finrank_eq]
    apply spanning_dimension_sum
    apply Submodule.orthogonal_eq_bot_iff.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply hspan m v
    intro z j
    exact Submodule.inner_right_of_mem_orthogonal
      ((le_iSup (fun z => L z m) z) (Submodule.subset_span ⟨j,rfl⟩)) hv
  apply Nat.le_of_mul_le_mul_right _ hR
  calc
    Fintype.card M * Fintype.card R = ∑ _m : M, Fintype.card R := by simp
    _ ≤ ∑ m, ∑ z, Module.finrank ℂ (L z m) := Finset.sum_le_sum fun m _ => hl m
    _ = ∑ z, ∑ m, Module.finrank ℂ (L z m) := Finset.sum_comm
    _ ≤ ∑ _z : Z, Fintype.card R := Finset.sum_le_sum fun z _ => hu z
    _ = Fintype.card Z * Fintype.card R := by simp

end Quantum

#print axioms Quantum.measurement_rank_bound
