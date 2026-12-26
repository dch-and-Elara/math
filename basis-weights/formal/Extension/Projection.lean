import Extension.Geometry
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The dimension profile of genuine joint linear projections. -/

open scoped BigOperators

namespace SS3

variable {ι K U : Type*} {V : ι → Type*} [Field K]
  [AddCommGroup U] [Module K U] [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- The joint map to the product of the target spaces indexed by `J`. -/
def jointProjection (π : (i : ι) → U →ₗ[K] V i) (J : Set ι) :
    U →ₗ[K] ((i : J) → V i) :=
  LinearMap.pi fun i : J => π i

@[simp] theorem jointProjection_apply (π : (i : ι) → U →ₗ[K] V i) (J : Set ι)
    (x : U) (i : J) : jointProjection π J x i = π i x := rfl

/-- The row space of a projection in the algebraic dual of the common domain. -/
def projectionRows (π : (i : ι) → U →ₗ[K] V i) (i : ι) : Submodule K (Module.Dual K U) :=
  LinearMap.range (π i).dualMap

/-- The rank profile computed directly from the ranges of the joint maps. -/
noncomputable def projectionRankProfile (π : (i : ι) → U →ₗ[K] V i) (J : Set ι) : ℕ :=
  Module.finrank K (LinearMap.range (jointProjection π J))

variable [Fintype ι]

/-- The row space of the joint map is the sum of the individual row spaces. -/
theorem jointProjection_range_dualMap (π : (i : ι) → U →ₗ[K] V i) (J : Set ι) :
    LinearMap.range (jointProjection π J).dualMap = ⨆ i ∈ J, projectionRows π i := by
  classical
  rw [← iSup_subtype'' J]
  apply le_antisymm
  · rintro _ ⟨φ, rfl⟩
    let component (i : J) : Module.Dual K (V i) :=
      φ.comp (LinearMap.single K (fun j : J => V j) i)
    have hsum : (jointProjection π J).dualMap φ = ∑ i : J, (π i).dualMap (component i) := by
      ext x
      simp only [LinearMap.dualMap_apply, LinearMap.sum_apply, component,
        LinearMap.comp_apply, LinearMap.single_apply]
      rw [← map_sum]
      congr 1
      exact (LinearMap.sum_single_apply (fun j : J => V j) (jointProjection π J x)).symm
    rw [hsum]
    exact Submodule.sum_mem_iSup fun i => LinearMap.mem_range_self (π i).dualMap (component i)
  · apply iSup_le
    intro i
    rintro _ ⟨φ, rfl⟩
    exact ⟨φ.comp (LinearMap.proj i), rfl⟩

/-- The genuine joint projection ranks are the dimension profile of the row spaces. -/
theorem projectionRankProfile_eq_dimensionProfile (π : (i : ι) → U →ₗ[K] V i) :
    projectionRankProfile π = dimensionProfile (projectionRows π) := by
  funext J
  rw [projectionRankProfile, dimensionProfile, ← jointProjection_range_dualMap,
    LinearMap.finrank_range_dualMap_eq_finrank_range]

variable {G : Type*} [AddCommGroup G] [CharZero K] [FiniteDimensional K U]

/-- The linear rank-profile bound for a family of projections with individual target spaces. -/
theorem projectionProfile_bound (π : (i : ι) → U →ₗ[K] V i) (w : ι → G) :
    profileBound (projectionRankProfile π) w (profileImage (projectionRankProfile π) w) := by
  rw [projectionRankProfile_eq_dimensionProfile]
  exact dimensionProfile_bound (projectionRows π) w

end SS3
