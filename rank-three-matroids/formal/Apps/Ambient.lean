import Apps.FiniteImage
import Apps.Localization
import Apps.LocalPair

/-! Arbitrary abelian groups with finite lists. In addition to the rank-three
theorem, the argument gives a uniform six-value alternative in every rank. -/
open Set Journal.Weights
namespace SS3
variable {G E : Type*} [AddCommGroup G]

noncomputable def effectiveMass (M : Matroid E) (W : E → Set G) : ℕ :=
  mass M (project (periodQuotient (sums M W)) W)

noncomputable def effectiveCount (M : Matroid E) (W : E → Set G) : ℕ :=
  (periodQuotient (sums M W) '' sums M W).ncard

variable [Finite E] {M : Matroid E} {W : E → Set G}

/-- Reduction to an aperiodic finite group of labels. -/
theorem effective_model (M : Matroid E) (W : E → Set G) (hv : Valid W)
    (hf : ∀ e, (W e).Finite) :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Finite B) (V : E → Set B),
      Valid V ∧ Aperiodic (sums M V) ∧ (sums M V).ncard = effectiveCount M W ∧
      mass M V = effectiveMass M W := by
  let q := periodQuotient (sums M W)
  obtain ⟨B,hB,hfB,V,hv',ha',hc,hm⟩ := finite_image_model M (project q W) (hv.project q)
    (fun e => (hf e).image q) (projected_aperiodic M W)
  rw [sums_project] at hc
  exact ⟨B,hB,hfB,V,hv',ha',hc,hm⟩

omit [Finite E] in
theorem bound_of_effective (h : 1 + effectiveMass M W ≤ effectiveCount M W + rank M) :
    Bound M W := by
  apply bound_of_projected
  unfold FineBound
  rw [sums_project]
  exact h

theorem small_count_fine [Finite G] (hv : Valid W) (ha : Aperiodic (sums M W))
    (hc : (sums M W).ncard ≤ 5) : FineBound M W := by
  by_contra hh
  obtain ⟨N,V,t,hv',hs',ha',hr,_,hJ,hsub⟩ := localized_failure hv ha hh
  have ht := small_image_obstruction hv' hs' ha' (by omega) hJ
  have hi : (sums N V).ncard ≤ (sums M W).ncard :=
    ncard_le_ncard_of_injOn (fun x => t+x) hsub (fun _ _ _ _ h => add_left_cancel h)
  omega

theorem rank_three_abelian (M : Matroid E) (W : E → Set G)
    (hv : Valid W) (hf : ∀ e, (W e).Finite) (hr : rank M ≤ 3) : Bound M W := by
  obtain ⟨B,hB,hfB,V,_,ha,hc,hm⟩ := effective_model M W hv hf
  have h := fine_of_aperiodic_bound ha (schrijverSeymour_rank_le_three M V hr)
  apply bound_of_effective
  rwa [← hc,← hm]

/-- Every rank admits the usual bound truncated at six effective values. -/
theorem six_value_bound (M : Matroid E) (W : E → Set G) (hv : Valid W)
    (hf : ∀ e, (W e).Finite) :
    min 6 (1 + effectiveMass M W - rank M) ≤ effectiveCount M W := by
  obtain ⟨B,hB,hfB,V,hv',ha,hc,hm⟩ := effective_model M W hv hf
  by_cases h : (sums M V).ncard ≤ 5
  · have hh := small_count_fine hv' ha h
    unfold FineBound at hh
    omega
  · omega

theorem bound_small_image (M : Matroid E) (W : E → Set G) (hv : Valid W)
    (hf : ∀ e, (W e).Finite) (hc : effectiveCount M W ≤ 5) : Bound M W := by
  apply bound_of_effective
  have := six_value_bound M W hv hf
  omega

theorem bound_small_excess (M : Matroid E) (W : E → Set G) (hv : Valid W)
    (hf : ∀ e, (W e).Finite) (hm : effectiveMass M W ≤ rank M + 5) : Bound M W := by
  apply bound_of_effective
  have := six_value_bound M W hv hf
  omega

end SS3
