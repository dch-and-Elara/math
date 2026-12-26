import SS3.Two
import SS3.Small
import SS3.Reduction
import SS3.Local
import SS3.Kneser

open Set Journal.Weights
open scoped Matroid Pointwise

namespace SS3

variable {E G : Type*} [Finite E] [Finite G] [AddCommGroup G]

/-- The full period-corrected bound in ranks zero, one, and two. -/
theorem bound_rank_le_two (M : Matroid E) (W : E → Set G) (hv : Valid W)
    (hr : rank M ≤ 2) : Bound M W := by
  apply bound_of_projected
  let q := periodQuotient (sums M W)
  by_cases h : rank M ≤ 1
  · exact fineBound_rank_le_one M (project q W) (hv.project q) h
  · have ht : rank M = 2 := by omega
    exact fineBound_rank_two M (project q W) (hv.project q) ht (projected_aperiodic M W)

/-- The contracted fibre ranks and the list at the contracted element are bounded
on the quotient by the period group of their sumset. -/
theorem contract_project_bound (M : Matroid E) (W : E → Set G) (hv : Valid W)
    (hr : rank M = 3) (e : E) (he : M.IsNonloop e) :
    let C := M ／ ({e} : Set E)
    let U := W e + sums C W
    let q := periodQuotient U
    mass C (project q W) + (q '' W e).ncard ≤ (q '' U).ncard + 2 := by
  let C := M ／ ({e} : Set E)
  let U := W e + sums C W
  let q := periodQuotient U
  change mass C (project q W) + (q '' W e).ncard ≤ (q '' U).ncard + 2
  have hrC : rank C = 2 := by
    have h : rank C + 1 = rank M := rank_contract_add M e he
    omega
  have ha : Aperiodic (sums C (project q W)) := by
    rw [sums_project]
    exact aperiodic_project_right (W e) (sums C W)
  have hFine := fineBound_rank_two C (project q W) (hv.project q) hrC ha
  unfold FineBound at hFine
  rw [sums_project, hrC] at hFine
  have hKneser : (q '' W e).ncard + (q '' sums C W).ncard ≤ (q '' U).ncard + 1 :=
    kneser_projected (W e) (sums C W) (hv e) (sums_nonempty C W hv)
  omega

end SS3
