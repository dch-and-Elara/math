import Apps.Direct

namespace SS3

variable {ι G : Type*} {D : ι → Type*}

/-- Finite weight lists give all summands a common finite support, even when the
ambient weight group is infinite. -/
theorem mass_sigma_infinite [Fintype ι] [∀ i, Finite (D i)]
    (M : (i : ι) → Matroid (D i)) (W : (i : ι) → D i → Set G)
    (hf : ∀ i e, (W i e).Finite) :
    mass (Matroid.sigma M) (sigmaWeights W) = ∑ i, mass (M i) (W i) := by
  classical
  let U : Set G := ⋃ i, ⋃ e, W i e
  have hU : U.Finite := Set.finite_iUnion fun i => Set.finite_iUnion (hf i)
  let T := hU.toFinset
  have hpoint (g : G) : rk (Matroid.sigma M) (fibre (sigmaWeights W) g) =
      ∑ i, rk (M i) (fibre (W i) g) :=
    rk_sigma M (fibre (sigmaWeights W) g)
  have hzero (i : ι) (g : G) (hg : g ∉ T) : rk (M i) (fibre (W i) g) = 0 := by
    have hempty : fibre (W i) g = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro e he
      exact hg (hU.mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨e, he⟩⟩))
    simp [rk, hempty, Matroid.eRk_empty]
  have hsupport (i : ι) : Function.support (fun g => rk (M i) (fibre (W i) g)) ⊆ (T : Set G) := by
    intro g hg
    by_contra ht
    exact hg (hzero i g ht)
  have htotal : Function.support (fun g => rk (Matroid.sigma M) (fibre (sigmaWeights W) g)) ⊆
      (T : Set G) := by
    intro g hg
    by_contra ht
    exact hg ((hpoint g).trans (Finset.sum_eq_zero fun i _ => hzero i g ht))
  calc
    mass (Matroid.sigma M) (sigmaWeights W) = ∑ g ∈ T, rk (Matroid.sigma M) (fibre (sigmaWeights W) g) :=
      finsum_eq_sum_of_support_subset _ htotal
    _ = ∑ g ∈ T, ∑ i, rk (M i) (fibre (W i) g) := Finset.sum_congr rfl fun g _ => hpoint g
    _ = ∑ i, ∑ g ∈ T, rk (M i) (fibre (W i) g) := Finset.sum_comm
    _ = ∑ i, mass (M i) (W i) := Finset.sum_congr rfl fun i _ =>
      (finsum_eq_sum_of_support_subset _ (hsupport i)).symm

end SS3
