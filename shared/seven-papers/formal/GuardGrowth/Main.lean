import GuardGrowth.Clones
import GuardGrowth.Defects
import GuardGrowth.DetRates
import GuardGrowth.Gap
import GuardGrowth.Regular
import GuardGrowth.Seven

namespace Width.GuardGrowth

open Filter Set
open scoped Topology

/-- The common exponential growth rate is both the supremum over actual
closed codes and the infimum of the lifted finite product bounds. -/
theorem bounded_width_jsr {A S : Type*} [Fintype A] [Fintype S]
    (r : A → A → Prop) (s : S) (a : A) (hr : ∀ b, r b b) :
    let R := upperRate (codeMax r s)
    Tendsto (nthRoot (codeMax r s)) atTop (𝓝 R) ∧
    Tendsto (nthRoot (productMax r s a)) atTop (𝓝 R) ∧
    IsLUB (nthRoot (codeMax r s) '' Ici 1) R ∧
    IsGLB (nthRoot (productMax r s a) '' Ici 1) R := by
  have hA := accepted_growth_eq_bounded_width_rate r s a hr
  have hB := lifted_growth_eq_bounded_width_rate r s a hr
  refine ⟨hA,hB,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨n,hn,rfl⟩
    exact root_le_upperRate _ _ (codeMax_zero r s a hr)
      (fun i j => codeMax_supermul r s a i j hr) (productMax_submul r s a)
      (fun i => codeMax_le_productMax r s a i hr) hn
  · intro x hx
    exact le_of_tendsto hA ((eventually_ge_atTop 1).mono (fun _ hn =>
      hx (mem_image_of_mem _ hn)))
  · rintro _ ⟨n,hn,rfl⟩
    exact (bounded_width_growth_squeeze r s a hr hn).2
  · intro x hx
    exact ge_of_tendsto hB ((eventually_ge_atTop 1).mono (fun _ hn =>
      hx (mem_image_of_mem _ hn)))

#print axioms guard_update
#print axioms Run.code
#print axioms code_encodes_run
#print axioms codeScore_of_width
#print axioms cut_theta_step
#print axioms cut_perfect_step
#print axioms perfect_run_bound
#print axioms perfect_defect_bound
#print axioms defect_liminf
#print axioms width_four_exact
#print axioms ambiguous_width_two
#print axioms prefix_clone_values
#print axioms fractional_optimum
#print axioms cycleFive_fractional_exact
#print axioms width_five_upper
#print axioms GuardPath.closed_count
#print axioms productMax_padding
#print axioms bounded_width_growth_squeeze
#print axioms bounded_width_jsr
#print axioms bounded_width_log_gap
#print axioms Det.template_column_le
#print axioms Det.short_connection
#print axioms Det.score_of_width
#print axioms Det.path_of_score
#print axioms Det.Good.score
#print axioms Det.maxCode_supermul
#print axioms Det.path_of_product
#print axioms Det.Good.product
#print axioms Det.maxProduct_submul
#print axioms Det.maxProduct_le
#print axioms Det.padding
#print axioms Det.squeeze
#print axioms Det.jsr
#print axioms Det.log_gap_le
#print axioms Det.lower_tendsto
#print axioms Det.log_gap_tendsto
#print axioms Det.approximation
#print axioms Det.rate_le_unambiguous
#print axioms Det.sup_det_eq_capacity
#print axioms bounded_width_rate_le_theta
#print axioms sup_width_eq_capacity
#print axioms radius_ne
#print axioms no_finiteness_at_theta
#print axioms fixed_rate_eq_radius
#print axioms fixed_uniform
#print axioms regular_strict
#print axioms dfa_uniform
#print axioms seven_width_four
#print axioms seven_no_finiteness
#print axioms seven_stationary

end Width.GuardGrowth