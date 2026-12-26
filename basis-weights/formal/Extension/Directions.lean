import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

open Set
open scoped BigOperators Pointwise

namespace SS3

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- The direction subspace of a finite Minkowski sum is the sum of the individual directions. -/
theorem vectorSpan_finsetSum (A : ι → Set V) (hA : ∀ i, (A i).Nonempty) (J : Finset ι) :
    vectorSpan ℝ (∑ i ∈ J, A i) = ⨆ i ∈ (J : Set ι), vectorSpan ℝ (A i) := by
  classical
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨f, hf, rfl⟩ := (Set.mem_finsetSum J A x).mp hx
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum J A y).mp hy
    change (∑ i ∈ J, f i) - (∑ i ∈ J, g i) ∈ _
    rw [← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro i hi
    exact (le_iSup₂ (f := fun i (_ : i ∈ (J : Set ι)) => vectorSpan ℝ (A i)) i hi)
      (by simpa only [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (hf hi) (hg hi))
  · refine iSup₂_le fun i hi => ?_
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    let p (j : ι) := (hA j).choose
    have hp (z : V) (hz : z ∈ A i) :
        (∑ j ∈ J, Function.update p i z j) ∈ ∑ j ∈ J, A j := by
      apply Set.finsetSum_mem_finsetSum
      intro j _
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hz
      · rw [Function.update_of_ne hj]
        exact (hA j).choose_spec
    have heq : (∑ j ∈ J, Function.update p i x j) - (∑ j ∈ J, Function.update p i y j) =
        x - y := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp only [Function.update_self]
      · intro j _ hj
        rw [Function.update_of_ne hj, Function.update_of_ne hj, sub_self]
      · exact fun hn => (hn hi).elim
    have hdiff := vsub_mem_vectorSpan ℝ (hp x hx) (hp y hy)
    change x - y ∈ vectorSpan ℝ (∑ j ∈ J, A j)
    simpa only [vsub_eq_sub, heq] using hdiff

/-- The affine dimension of a finite Minkowski sum is the dimension of the joint directions. -/
theorem finrank_vectorSpan_finsetSum (A : ι → Set V) (hA : ∀ i, (A i).Nonempty)
    (J : Finset ι) :
    Module.finrank ℝ (vectorSpan ℝ (∑ i ∈ J, A i)) =
      Module.finrank ℝ (⨆ i ∈ (J : Set ι), vectorSpan ℝ (A i) : Submodule ℝ V) :=
  congrArg (fun P : Submodule ℝ V => Module.finrank ℝ P) (vectorSpan_finsetSum A hA J)

/-- The dimension of the span of the directions from a set of indices. -/
noncomputable def minkowskiDirectionRank (A : ι → Set V) (J : Set ι) : ℕ :=
  Module.finrank ℝ (⨆ i ∈ J, vectorSpan ℝ (A i) : Submodule ℝ V)

theorem minkowskiDirectionRank_coe_finset (A : ι → Set V) (hA : ∀ i, (A i).Nonempty)
    (J : Finset ι) :
    minkowskiDirectionRank A (J : Set ι) = Module.finrank ℝ (vectorSpan ℝ (∑ i ∈ J, A i)) :=
  (finrank_vectorSpan_finsetSum A hA J).symm

theorem minkowskiDirectionRank_eq_finrank_sum [Finite ι] (A : ι → Set V)
    (hA : ∀ i, (A i).Nonempty) (J : Set ι) :
    minkowskiDirectionRank A J =
      Module.finrank ℝ (vectorSpan ℝ (∑ i ∈ (Set.toFinite J).toFinset, A i)) := by
  have h := minkowskiDirectionRank_coe_finset A hA (Set.toFinite J).toFinset
  rwa [Set.Finite.coe_toFinset] at h

end SS3
