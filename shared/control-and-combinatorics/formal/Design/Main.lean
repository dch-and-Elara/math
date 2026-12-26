import Design.Uniform
import Forests.Assembly
import Ordinary.Gap

namespace Journal.Forests

/-- The intermediate split pair, including its individual and common optima. -/
theorem split_result {k t : ℕ} (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    SplitResult k t :=
  split_result_of_uniform hk ht (uniform_split hk ht)

/-- Theorem 1 of the edited paper. The only inputs are the two size conditions. -/
theorem commonForestCover {k t : ℕ} (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    RelabelResult hk t :=
  relabel_result_of_uniform hk ht (uniform_split hk ht)

/-- The two common optima violate the proposed additive one bound. -/
theorem commonForestGap {k t : ℕ} (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    (relabelG hk t).ExactColouring (relabelH hk t) (k+1) ∧
    FractionalExact (relabelG hk t) (relabelH hk t) (splitValue k t) ∧
    splitValue k t + 1 < ((k + 1 : ℕ) : ℝ) := by
  have h := commonForestCover hk ht
  refine ⟨h.commonInteger, h.commonFractional, ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  exact add_lt_add_left (splitValue_bounds_nat hk ht).2 _

theorem example52 :
    RelabelResult (k := 2) (by decide) 4 ∧ splitValue 2 4 = (24 : ℝ) / 13 :=
  ⟨commonForestCover (by decide) (by decide), splitValue_two_four⟩

#print axioms split_result
#print axioms commonForestCover
#print axioms commonForestGap
#print axioms example52
#print axioms splitGap_minimum_tendsto

end Journal.Forests

