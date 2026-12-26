import Apps.TorsionGap
import Apps.Forbidden

/-! Rank-free tests for avoiding prescribed sums. -/
open Set Journal.Weights
namespace SS3
variable {G E : Type*} [AddCommGroup G] [Finite E]
variable {M : Matroid E} {W : E → Set G} {F : Set G}

/-- A rectangle of distinct points in the period quotient lifts to one
in the original sumset, since the fourth point may be shifted by any period. -/
theorem WeakSidon.quotient {S : Set G} (hw : WeakSidon S) :
    WeakSidon (periodQuotient S '' S) := by
  let q := periodQuotient S
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ hab hac had hbc hbd hcd he
  let z := b+c-a
  have hz : q z = q d := by
    change q a + q d = q b + q c at he
    rw [show z = b+c-a from rfl, map_sub, map_add, ← he, add_sub_cancel_left]
  have hzs : z ∈ S := by
    have ht : z-d ∈ periods S := (QuotientAddGroup.eq_zero_iff (N := periods S) _).mp
      (show q (z-d) = 0 by rw [map_sub,hz,sub_self])
    simpa only [add_comm d (z-d),sub_add_cancel] using (mem_periods.mp ht d).mpr hd
  exact hw a ha b hb c hc z hzs (fun e => hab (congrArg q e)) (fun e => hac (congrArg q e))
    (fun e => had ((congrArg q e).trans hz)) (fun e => hbc (congrArg q e))
    (fun e => hbd ((congrArg q e).trans hz)) (fun e => hcd ((congrArg q e).trans hz))
    (by unfold z; abel)

variable [Finite G]

omit [Finite E] in
/-- To avoid a forbidden set, the rank inequality need only hold when
every attainable sum is forbidden. -/
theorem outside_of_test (h : ∀ K : AddSubgroup G,
    rank M + forbiddenCosetCount K F ≤ mass M (project (QuotientAddGroup.mk' K) W))
    (hb : sums M W ⊆ F → Bound M W) : (sums M W \ F).Nonempty := by
  by_contra! hnone
  have hsub : sums M W ⊆ F := fun x hx => by
    by_contra hxF
    have hmem : x ∈ sums M W \ F := ⟨hx,hxF⟩
    rw [hnone] at hmem
    exact hmem
  have hc := forbidden_sums_bound M W (hb hsub) F
  rw [hnone,ncard_empty,zero_add] at hc
  exact (Nat.not_succ_le_self _) (by rw [Nat.add_comm 1] at hc; exact hc.trans (h _))

/-- In arbitrary rank, the same feasibility test works for a weak Sidon
forbidden set of any size. -/
theorem outside_weakSidon (hv : Valid W) (hw : WeakSidon F)
    (h : ∀ K : AddSubgroup G,
      rank M + forbiddenCosetCount K F ≤ mass M (project (QuotientAddGroup.mk' K) W)) :
    (sums M W \ F).Nonempty := by
  apply outside_of_test h
  intro hs
  apply bound_of_weakSidon hv
  apply WeakSidon.quotient
  exact fun a ha b hb c hc d hd => hw a (hs ha) b (hs hb) c (hs hc) d (hs hd)

/-- At each subgroup use either the number of surviving cosets or the
total number of their points minus the forbidden budget. -/
def EnoughOutside (M : Matroid E) (W : E → Set G) (F : Set G) (n : ℕ) : Prop :=
  ∀ K : AddSubgroup G,
    let m := mass M (project (QuotientAddGroup.mk' K) W)
    n + (rank M + forbiddenCosetCount K F) ≤ 1 + m ∨
      n + F.ncard + Nat.card K * rank M ≤ Nat.card K * (1 + m)

omit [Finite E] in
theorem many_outside (hb : Bound M W) {n : ℕ} (h : EnoughOutside M W F n) :
    n ≤ (sums M W \ F).ncard := by
  rcases h (periods (sums M W)) with hl | hr
  · exact Nat.le_of_add_le_add_right (hl.trans (forbidden_sums_bound M W hb F))
  have hh := Nat.le_of_add_le_add_right (hr.trans hb)
  have hu := ncard_le_ncard (show sums M W ⊆ (sums M W \ F) ∪ F by
    intro x hx
    by_cases hy : x ∈ F
    · exact Or.inr hy
    · exact Or.inl ⟨hx,hy⟩)
  exact Nat.le_of_add_le_add_right (hh.trans (hu.trans (ncard_union_le _ _)))

/-- A uniform version giving several *distinct* allowed values. -/
theorem many_outside_small {p n : ℕ} (hv : Valid W)
    (ht : NoNTorsion (Nat.factorial (p-1)) G) (hsize : F.ncard + n ≤ p * (p+1) + 1)
    (h : EnoughOutside M W F n) :
    n ≤ (sums M W \ F).ncard := by
  by_cases hb : Bound M W
  · exact many_outside hb h
  have hnot : ¬ effectiveCount M W ≤ p * (p+1) :=
    fun hc => hb (bound_of_torsion_image hv (fun _ => Set.toFinite _) ht hc)
  have him : effectiveCount M W ≤ (sums M W).ncard := ncard_image_le
  have hu := ncard_le_ncard (show sums M W ⊆ (sums M W \ F) ∪ F by
    intro x hx
    by_cases hy : x ∈ F
    · exact Or.inr hy
    · exact Or.inl ⟨hx,hy⟩)
  have := hu.trans (ncard_union_le _ _)
  omega

theorem outside_six (hv : Valid W) (hsize : F.ncard ≤ 6)
    (h : ∀ K : AddSubgroup G,
      rank M + forbiddenCosetCount K F ≤ mass M (project (QuotientAddGroup.mk' K) W)) :
    (sums M W \ F).Nonempty :=
  (ncard_pos (Set.toFinite _)).mp
    (many_outside_small (p := 2) (n := 1) hv (noOneTorsion _) (Nat.add_le_add_right hsize _)
      fun K => Or.inl (Nat.add_le_add_left (h K) _))

end SS3
