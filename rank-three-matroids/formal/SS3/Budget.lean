import SS3.Model
import SS3.Lower
import SS3.Ceiling

/-! The local adjusted ceiling and the exact rank-deficit budget.
The contraction has rank two. Its quotient is aperiodic, so no minimality
assumption on the number of ground elements is needed. -/
open Set Journal.Weights
open scoped Classical Pointwise Matroid
noncomputable section
namespace SS3

variable {E G : Type*} [AddCommGroup G] [Finite G] [Finite E]
variable {M : Matroid E} {W : E → Set G}

/-- Every failure of the proposed bound reduces to a saturated rank-three failure. -/
theorem bad_of_failure (hv : Valid W) (hr : rank M ≤ 3) (hf : ¬ Bound M W) :
    ∃ V : E → Set (G ⧸ periods (sums M W)), Bad M V := by
  have h3 : rank M = 3 := by
    have h : ¬ rank M ≤ 2 := fun h => hf (bound_rank_le_two M W hv h)
    omega
  obtain ⟨V,hv',hs,ha,hne⟩ := saturated_counterexample hv hf
  unfold FineBound at hne
  exact ⟨V,hv',hs,h3,ha,by omega⟩

/-- On a coarse coset, take the contracted rank plus one for incidence with the list. -/
def adjusted (M : Matroid E) (W : E → Set G) (e : E)
    {Q : Type*} [AddCommGroup Q] (q : G →+ Q) (t : Q) : ℕ :=
  rk (M ／ ({e} : Set E)) (fibre (project q W) t) + if t ∈ q '' W e then 1 else 0

def ceilingProfile (M : Matroid E) (W : E → Set G) (e : E) (g : G) : ℕ :=
  let q := periodQuotient (through M W e)
  adjusted M W e q (q g)

def loss (M : Matroid E) (W : E → Set G) (e : E) : ℕ :=
  total fun g => ceilingProfile M W e g - profile M W g

def omissions (M : Matroid E) (W : E → Set G) (e : E) : ℕ :=
  (sums M W \ through M W e).ncard

def surplus (M : Matroid E) (W : E → Set G) : ℕ := mass M W - (sums M W).ncard

omit [Finite E] [Finite G] in
theorem adjusted_total (M : Matroid E) (W : E → Set G) (e : E)
    {Q : Type*} [AddCommGroup Q] [Finite Q] (q : G →+ Q) :
    total (adjusted M W e q) = mass (M ／ ({e} : Set E)) (project q W) + (q '' W e).ncard := by
  let := Fintype.ofFinite Q
  unfold total adjusted mass
  rw [← finsum_mem (q '' W e)]
  simp only [finsum_eq_sum_of_fintype, Finset.sum_add_distrib]

omit [Finite G] in
theorem Bad.le_ceiling (hb : Bad M W) {e : E} (he : M.IsNonloop e) (g : G) :
    profile M W g ≤ ceilingProfile M W e g :=
  rank_le_ceiling M W hb.sat e he (periodQuotient (through M W e)) g

omit [Finite G] [Finite E] in
theorem Bad.ceiling_invariant (hb : Bad M W) {e : E} (he : M.IsNonloop e) :
    Invariant (periods (W e)) (ceilingProfile M W e) := by
  intro g x hx
  have hx' : x ∈ periods (through M W e) := by
    unfold through
    rwa [through_periods M W hb.sat e he]
  have heq : periodQuotient (through M W e) g = periodQuotient (through M W e) (g + x) :=
    (QuotientAddGroup.mk'_eq_mk' _).mpr ⟨x,hx',rfl⟩
  exact congrArg (adjusted M W e (periodQuotient (through M W e))) heq.symm

theorem Bad.ceiling_total_le (hb : Bad M W) {e : E} (he : M.IsNonloop e) :
    total (ceilingProfile M W e) ≤ (through M W e).ncard + 2 * Nat.card (periods (W e)) := by
  let U := through M W e
  let q := periodQuotient U
  have h : total (adjusted M W e q) ≤ (q '' U).ncard + 2 := by
    rw [adjusted_total]
    exact contract_project_bound M W hb.valid hb.rank_eq e he
  have h' := Nat.mul_le_mul_left (Nat.card (periods U)) h
  have hper : periods U = periods (W e) := through_periods M W hb.sat e he
  rw [Nat.mul_add, ← ncard_eq_card_periods_mul U, Nat.mul_comm _ 2] at h'
  rw [← hper]
  refine le_trans ?_ h'
  have hsum := finsum_quotient (periods U) (adjusted M W e q)
  exact hsum.le

theorem Bad.loss_add_mass (hb : Bad M W) {e : E} (he : M.IsNonloop e) :
    loss M W e + mass M W = total (ceilingProfile M W e) := by
  let := Fintype.ofFinite G
  change (∑ᶠ g, (ceilingProfile M W e g - profile M W g)) + (∑ᶠ g, profile M W g) = _
  simp only [total, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ => Nat.sub_add_cancel (hb.le_ceiling he g)

omit [Finite E] in
theorem omissions_add_through {e : E} (he : M.IsNonloop e) :
    omissions M W e + (through M W e).ncard = (sums M W).ncard :=
  ncard_sdiff_add_ncard_of_subset (through_subset_sums M W e he)

theorem Bad.budget (hb : Bad M W) {e : E} (he : M.IsNonloop e) :
    surplus M W + omissions M W e + loss M W e ≤ 2 * Nat.card (periods (W e)) := by
  have h := hb.ceiling_total_le he
  have hl := hb.loss_add_mass he
  have ho := omissions_add_through (W := W) he
  have hp := hb.excess
  unfold surplus
  omega

theorem Bad.order_gt_one (hb : Bad M W) {J : AddSubgroup G} (hJ : Actual M W J) :
    1 < Nat.card J := by
  obtain ⟨e,he,rfl⟩ := hJ
  have h := hb.budget he
  have hp := hb.excess
  unfold surplus at h
  omega

end SS3
