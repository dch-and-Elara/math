import Apps.Symmetric
import Apps.Ambient

open Set Journal.Weights

namespace SS3

variable {E G : Type*} [Finite E] [AddCommGroup G]

/-- The singleton bound holds at rank at most three or corank at most five. -/
theorem singleton_bound_rank_or_corank (M : Matroid E) (w : E → G)
    (h : rank M ≤ 3 ∨ rank M✶ ≤ 5) : Bound M (fun e => {w e}) := by
  have hv : Valid (fun e => {w e}) := fun e => ⟨w e, mem_singleton _⟩
  have hfin (e : E) : ({w e} : Set G).Finite := finite_singleton _
  rcases h with hr | hd
  · exact rank_three_abelian M _ hv hfin hr
  · apply bound_small_excess M _ hv hfin
    exact (corank_mass_bound M w).trans (Nat.add_le_add_left hd (rank M))

/-- At rank or corank at most three, use the larger of the primal and dual
excesses on the period quotient of the original basis sumset. -/
theorem symmetric_singleton_bound (M : Matroid E) (w : E → G)
    (h : rank M ≤ 3 ∨ rank M✶ ≤ 3) :
    let S := basisSums M w
    let H := periods S
    let A := fun q : G ⧸ H => {e ∈ M.E | QuotientAddGroup.mk' H (w e) = q}
    (Nat.card H : ℤ) * (1 + max
      (((∑ᶠ q : G ⧸ H, rk M (A q) : ℕ) : ℤ) - (rank M : ℤ))
      (((∑ᶠ q : G ⧸ H, rk M✶ (A q) : ℕ) : ℤ) - (rank M✶ : ℤ))) ≤ (S.ncard : ℤ) := by
  apply symmetric_of_corank M w h
  intro N hn
  exact singleton_bound_rank_or_corank N w (hn.imp id (fun hd => hd.trans (by decide)))

/-- A singleton counterexample has rank at least four, corank at least six,
and at least ten ground elements. -/
theorem singleton_failure_size (M : Matroid E) (w : E → G)
    (hf : ¬ Bound M (fun e => {w e})) :
    4 ≤ rank M ∧ 6 ≤ rank M✶ ∧ 10 ≤ M.E.ncard := by
  have hr : ¬ rank M ≤ 3 := fun h => hf (singleton_bound_rank_or_corank M w (Or.inl h))
  have hd : ¬ rank M✶ ≤ 5 := fun h => hf (singleton_bound_rank_or_corank M w (Or.inr h))
  have hsize := rank_add_dual_rank M
  exact ⟨by omega, by omega, by omega⟩

end SS3
