import Article.Upgrade

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

def any (I B : Type) : Lists I B := fun _ _ => True
def sites (R : Finset I) (b : I → P) (p : P) := R.filter fun i => b i=p

omit [Fintype B] [Fintype I] in
theorem circulating (ne : 2 ≤ K.card) (g : Set.InjOn x K) : Route (any I B) x K := by
  let _ : NeZero K.card := ⟨by omega⟩
  let _ : Fact (1 < K.card) := ⟨ne⟩
  let e : K ≃ ZMod K.card := Fintype.equivOfCardEq (by simp [ZMod.card])
  let τ : Perm K := (e.trans (Equiv.addRight 1)).trans e.symm
  have n (i : K) : τ i≠i := by
    intro a
    have k := congrArg e a
    change e (e.symm (e i+1))=e i at k
    rw [e.apply_symm_apply,add_eq_left] at k
    exact one_ne_zero k
  refine ⟨card_pos.mp (by omega),move τ x,?_,?_⟩
  · funext b
    symm
    exact (embedPerm K τ).sum_comp _ (fun j => if x j=b then 1 else 0)
      (fun i h => not_not.mp (fun a => h (Perm.ofSubtype_apply_of_not_mem _ a)))
  intro i hi
  refine ⟨?_,trivial⟩
  rw [move_in _ _ hi]
  exact fun a => n ⟨i,hi⟩ (Subtype.ext (g hi (τ ⟨i,hi⟩).property a).symm)

omit [Fintype I] [Fintype B] in
theorem used_slots (μ : P → ℕ) :
    (∑ a∈above μ 1, μ a) + budget μ 1 = size μ + (above μ 1).card := by
  have k (a) : (if 1 < μ a then μ a else 0) + min 1 (μ a) =
      μ a + if 1 < μ a then 1 else 0 := by split <;> omega
  unfold above size budget
  rw [card_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => k _

omit [Fintype I] [Fintype B] in
theorem layout {b : I → P} (g : Placement R x μ b) :
    ∃ H : Finset (Finset I), Routes R x (any I B) H ∧ H.card=(above μ 1).card ∧
      (H.biUnion id).card + budget μ 1 = size μ + (above μ 1).card := by
  let f := sites R b
  have card (p : P) : (f p).card = μ p := g.slots p
  have dis {p q : P} (n : p≠q) : Disjoint (f p) (f q) := by
    exact disjoint_left.mpr (fun _ h k => n ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2))
  have sz (p) (h : p∈above μ 1) : 2 ≤ (f p).card := by rw [card];exact (mem_filter.mp h).2
  have inj : Set.InjOn f (above μ 1) := by
    intro p hp q _ e
    obtain ⟨i,m⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (sz p hp))
    by_contra n
    exact disjoint_left.mp (dis n) m (e ▸ m)
  let H := (above μ 1).image f
  have L : Routes R x (any I B) H := by
    constructor
    · intro T k
      obtain ⟨p,_,rfl⟩ := mem_image.mp k
      exact filter_subset _ _
    · intro T k
      obtain ⟨p,m,rfl⟩ := mem_image.mp k
      exact circulating (sz p m) (fun i hi j hj =>
        g.inj _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1
          ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
    intro T k U j ne
    obtain ⟨p,_,rfl⟩ := mem_image.mp k
    obtain ⟨q,_,rfl⟩ := mem_image.mp j
    exact dis (fun e => ne (congrArg f e))
  have pair : (H:Set _).PairwiseDisjoint id := fun i hi j hj ne => L.dis i hi j hj ne
  refine ⟨H,L,card_image_iff.mpr inj,?_⟩
  rw [card_biUnion pair,show H=(above μ 1).image f from rfl,sum_image inj]
  simpa only [id_eq,card] using used_slots μ

omit [Fintype I] [Fintype B] in
theorem tail_supply {b : I → P} {π : P → ℕ} {k : ℕ} (g : Placement R x π b)
    (sm : ∀ p, μ p≤2) (u : Upgrade μ π k) (w : possible μ k) :
    ∃ H : Finset (Finset I), Routes R x (any I B) H ∧
      H.card=twos μ+(if k=1 then 1 else 0) ∧ (H.biUnion id).card > 2*twos μ := by
  obtain ⟨H,h,e,l⟩ := layout g
  have a := rise π 1
  have c := u.change 1
  have t := u.change 2
  have v := two_budget sm
  rw [u.total] at l
  rw [budget_all μ 2 sm] at t
  refine ⟨H,h,?_⟩
  rcases w.2 with rfl|⟨rfl,_⟩ <;> norm_num at * <;> omega

end
end Multislice
