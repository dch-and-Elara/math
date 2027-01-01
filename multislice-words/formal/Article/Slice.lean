import Article.Capacity

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 970000
variable {I B P G : Type} [Fintype P] [AddCommGroup G]
    {R : Finset I} {μ : P → ℕ} {S : Finset (Word I B)} {f : Word I B → G}
    {a : P} {i : I}

theorem table_erase (hi : i∈R) (c : I → ℕ) (x : Word I B) (l : ℕ) (b : B) :
    table R c x l b = (if c i=l ∧ x i=b then 1 else 0) + table (R.erase i) c x l b :=
  (add_sum_erase _ _ hi).symm

theorem table_agree (c d : I → ℕ) (h : ∀ j ∈ R, c j = d j) (x : Word I B) :
    table R c x = table R d x := by
  ext l b
  exact sum_congr rfl fun j hj => by rw [h _ hj]

theorem same_table_one (hi : i ∈ R) {c : I → ℕ} (u : ∀ j ∈ R, c j = c i → j=i)
    {x y : Word I B} (e : table R c x = table R c y) : x i = y i := by
  have h (w : Word I B) : table R c w (c i) (x i) = if w i = x i then 1 else 0 := by
    rw [table,sum_eq_single_of_mem i hi]
    · simp
    intro j hj ne
    simp [show c j ≠ c i from fun h => ne (u j hj h)]
  have t := congrFun (congrFun e (c i)) (x i)
  rw [h,h] at t
  by_contra n
  simp [Ne.symm n] at t

theorem restrict_check (h : Checks R μ S f) (len : R.card = size μ)
    (ha : Tall μ a) (pos : 0 < μ a) (hi : i∈R) (b : B) :
    Checks (R.erase i) (shorten μ a) (slice S i b) f := by
  intro c t
  let l := R.sup c + 1
  let d := Function.update c i l
  have n (j) (_hj : j ∈ R) (e : j≠i) : d j=c j := Function.update_of_ne e _ _
  have u (j) (hj : j∈R) (e : d j=d i) : j=i := by
    by_contra ne
    rw [n _ hj ne,show d i=l from Function.update_self _ _ _] at e
    have k := le_sup (f:=c) hj
    unfold l at e;omega
  have g : Forbidden R μ d := by
    obtain ⟨T,v⟩ := t
    have small : T.card < μ a := by
      by_contra! he
      rw [budget_all _ _ (fun j => (lower μ a j).trans ((ha j).trans he))] at v
      have k := card_filter_le (R.erase i) (fun j => c j ∈ T)
      rw [card_erase_of_mem hi,len] at k
      have := length_short pos
      omega
    rw [budget_short _ _ small] at v
    refine ⟨T,v.trans_le (card_le_card ?_)⟩
    intro j hj
    obtain ⟨hj,tj⟩ := mem_filter.mp hj
    obtain ⟨ne,jr⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨jr,by rwa [n _ jr ne]⟩
  intro x
  have eq (y : Word I B) : table (R.erase i) d y = table (R.erase i) c y :=
    table_agree _ _ (fun j hj => n j (mem_erase.mp hj).2 (mem_erase.mp hj).1) y
  unfold slice
  rw [filter_filter]
  apply fiber_sum (h d g)
  intro y _ z _ e
  have k := same_table_one hi u e
  have f' : table (R.erase i) c y = table (R.erase i) c z := by
    rw [←eq,←eq z]
    ext r s
    have t := congrFun (congrFun e r) s
    rw [table_erase hi,table_erase hi,k] at t
    exact Nat.add_left_cancel t
  rw [k,f']

theorem Valid.slice (v : Valid R μ S f) (ha : Tall μ a) (p : 0 < μ a)
    (hi : i ∈ R) {b : B} (hb : b ∈ letters S i) :
    Valid (R.erase i) (shorten μ a) (Multislice.slice S i b) f := by
  refine ⟨restrict_check v.check v.len ha p hi b,?_,?_,?_,
    fun x hx => v.nz x (mem_slice.mp hx).1,slice_nonempty.mpr hb⟩
  · rw [card_erase_of_mem hi,v.len,←length_short p];omega
  · intro x hx y hy j hj
    obtain ⟨xs,xe⟩ := mem_slice.mp hx
    obtain ⟨ys,ye⟩ := mem_slice.mp hy
    by_cases e : j=i
    · rw [e,xe,ye]
    exact v.const x xs y ys j (fun h => hj (mem_erase.mpr ⟨e,h⟩))
  intro x hx y hy
  obtain ⟨xs,xe⟩ := mem_slice.mp hx
  obtain ⟨ys,ye⟩ := mem_slice.mp hy
  ext t
  have e := congrFun (v.fixed _ xs _ ys) t
  unfold content at e ⊢
  rw [←add_sum_erase R _ hi,←add_sum_erase R (fun j => if y j=t then 1 else 0) hi,xe,ye] at e
  exact Nat.add_left_cancel e

end
end Multislice
