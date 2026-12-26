import SS3.Theorem
import SS3.Grid
import SS3.MixedBase
import SS3.CoreContribution

/-! General-rank reductions for the applications. -/
open Set Journal.Weights
open scoped Classical Pointwise Matroid
namespace SS3
variable {G E : Type*} [AddCommGroup G] {M : Matroid E} {W : E → Set G}

theorem periods_subleft {A B : Set G} (ha : Aperiodic (A+B)) : Aperiodic A := by
  have hshift (x : G) (hx : x ∈ periods A) (s : G) (hs : s ∈ A+B) : s+x ∈ A+B := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hs
    rw [add_right_comm]
    exact Set.add_mem_add ((mem_periods.mp hx _).mpr ha) hb
  intro x hx
  apply ha
  apply mem_periods.mpr
  intro s
  refine ⟨fun h => ?_, hshift _ hx _⟩
  simpa only [add_assoc,add_neg_cancel,add_zero] using hshift _ ((periods A).neg_mem hx) _ h

theorem periods_subright {A B : Set G} (ha : Aperiodic (A+B)) : Aperiodic B :=
  periods_subleft (A := B) (B := A) (by rwa [add_comm])

theorem fine_of_aperiodic_bound (ha : Aperiodic (sums M W)) (h : Bound M W) :
    FineBound M W := by
  let S := sums M W
  let q := periodQuotient S
  have hb : periods S = ⊥ := le_antisymm (fun x hx => AddSubgroup.mem_bot.mpr (ha x hx)) bot_le
  have hc := (periods S).eq_bot_iff_card.mp hb
  have hi : Function.Injective q := by
    intro x y hxy
    obtain ⟨t,ht,hty⟩ := (QuotientAddGroup.mk'_eq_mk' (periods S)).mp hxy
    simpa [ha t ht] using hty
  have hm : mass M W = mass M (project q W) := by
    apply finsum_eq_of_bijective q ⟨hi,QuotientAddGroup.mk'_surjective _⟩
    intro x
    have he : fibre (project q W) (q x) = fibre W x := by
      ext e
      exact hi.mem_set_image
    rw [he]
  change Nat.card (periods S) * (1 + mass M (project q W)) ≤ S.ncard + Nat.card (periods S) * rank M at h
  rw [hc,one_mul,one_mul,← hm] at h
  exact h

variable [Finite E] [Finite G]

/-- At an element with aperiodic list, one can descend to the contraction. -/
theorem contract_fine_failure (hv : Valid W) (hs : Saturated M W)
    (hbad : ¬ FineBound M W) {e : E} (he : M.IsNonloop e) (hp : Aperiodic (W e)) :
    Aperiodic (sums (M ／ ({e} : Set E)) W) ∧ ¬ FineBound (M ／ ({e} : Set E)) W := by
  let C := M ／ ({e} : Set E)
  let T := sums C W
  have haper : Aperiodic (W e + T) := by
    intro x hx
    apply hp x
    rwa [← through_periods M W hs e he]
  refine ⟨periods_subright haper,fun hf => hbad ?_⟩
  have hkn := kneser_aperiodic (W e) T (hv e) (sums_nonempty C W hv) haper
  have hu : (W e + T).ncard ≤ (sums M W).ncard := ncard_le_ncard (through_subset_sums M W e he)
  have hmass : mass M W ≤ mass C W + (W e).ncard := by
    have h := total_mono (rank_le_ceiling M W hs e he (AddMonoidHom.id G))
    change mass M W ≤ total (adjusted M W e (AddMonoidHom.id G)) at h
    rw [adjusted_total] at h
    have heq : project (AddMonoidHom.id G) W = W := by ext; simp [project]
    simpa only [heq,AddMonoidHom.coe_id,Set.image_id] using h
  have hr : rank C + 1 = rank M := rank_contract_add M e he
  change 1 + mass C W ≤ T.ncard + rank C at hf
  unfold FineBound
  omega

/-- A failure has an aperiodic saturated witness inside a translate of the
original sumset, of rank at least four, with nontrivial actual periods. -/
theorem localized_failure (hv : Valid W) (ha : Aperiodic (sums M W)) (hf : ¬ FineBound M W) :
    ∃ (N : Matroid E) (V : E → Set G) (t : G), Valid V ∧ Saturated N V ∧
      Aperiodic (sums N V) ∧ 4 ≤ rank N ∧ rank N ≤ rank M ∧
      (∀ e, N.IsNonloop e → 1 < Nat.card (periods (V e))) ∧
      (∀ x ∈ sums N V, t+x ∈ sums M W) := by
  induction hr : rank M using Nat.strong_induction_on generalizing M W with
  | ind n ih =>
    have hr4 : 4 ≤ rank M := by
      by_contra! h
      exact hf (fine_of_aperiodic_bound ha (schrijverSeymour_rank_le_three M W (by omega)))
    obtain ⟨V,hw,heq,hs⟩ := saturate M W
    have hv' : Valid V := fun e => (hv e).mono (hw e)
    have ha' : Aperiodic (sums M V) := heq.symm ▸ ha
    have hf' : ¬ FineBound M V := by
      unfold FineBound at *
      rw [heq]
      have := mass_mono M hw
      omega
    by_cases h : ∀ e, M.IsNonloop e → 1 < Nat.card (periods (V e))
    · exact ⟨M,V,0,hv',hs,ha',hr4,hr.le,h,fun x hx => by simpa only [zero_add,← heq] using hx⟩
    push Not at h
    obtain ⟨e,he,hle⟩ := h
    have hpos : 0 < Nat.card (periods (V e)) := Nat.card_pos
    have hb := (periods (V e)).eq_bot_iff_card.mpr (by omega)
    have hp : Aperiodic (V e) := fun x hx => AddSubgroup.mem_bot.mp (hb ▸ hx)
    obtain ⟨hac,hfc⟩ := contract_fine_failure hv' hs hf' he hp
    have hc := rank_contract_add M e he
    obtain ⟨N,U,t,hu,hns,hna,h4,hrn,hnu,hsub⟩ := ih _ (by rw [← hr]; exact Nat.lt_of_succ_le hc.le)
      hv' hac hfc rfl
    obtain ⟨v,hvV⟩ := hv' e
    refine ⟨N,U,v+t,hu,hns,hna,h4,by omega,hnu,fun x hx => ?_⟩
    rw [add_assoc,← heq]
    exact through_subset_sums M V e he (Set.add_mem_add hvV (hsub x hx))

end SS3
