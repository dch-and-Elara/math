import Article.Point

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
variable {I B G P : Type} [Fintype I] [Fintype P] [AddCommGroup G]
    {R K : Finset I} {a : P} {μ : P → ℕ} {ν : B → ℕ}

theorem pair_op {i j : I} (ne : i≠j) (x : Word I B) (c : G) :
    altOp {i,j} (dot x c) = dot x c - dot (sw x i j) c := by
  let K : Finset I := {i,j}
  let s : K := ⟨i,by simp [K]⟩
  let t : K := ⟨j,by simp [K]⟩
  have st : s≠t := fun h => ne (congrArg Subtype.val h)
  let τ := swap s t
  have r : τ ≠ 1 := fun h => st (by simpa [τ] using (DFunLike.congr_fun h s).symm)
  have full : (univ : Finset (Perm K)) = {τ,1} := by
    symm
    exact eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_perm,Fintype.card_coe,card_pair ne,card_pair r];decide)
  have z : twists τ c = -c := by
    unfold τ
    convert twist_swap st c using 2;congr 1;exact Subsingleton.elim _ _
  change altOp K _ = _
  rw [dot_op,full,sum_pair r,z,move_swap,move_one,show twists (1:Perm K) c=c by simp [twists]]
  funext y
  change dot (sw x i j) (-c) y + dot x c y = _
  simp [dot,sub_eq_add_neg,add_comm];split <;> simp

theorem fewer_twos (h : μ a=2) : twos μ = twos (remove μ a) + 1 := by
  change number μ 2 = number (remove μ a) 2 + 1
  rw [parts_remove μ a (by decide : 0<2),ite_eq_left h,add_comm]

theorem no_twos (s : ∀ a, μ a ≤ 2) (e : twos μ=0) : ∀ a, μ a ≤ 1 := by
  intro t
  have h : μ t≠2 := fun k => (not_lt_of_ge e.le) (card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,k⟩⟩)
  have := s t;omega

omit [Fintype I] [Fintype P] in
theorem exchange_chain {x y : Word I B}
    (same : content K x = content K y) (out : ∀ i, i∉K → x i=y i)
    (A : Word I B → Prop) (base : A x)
    (step : ∀ z, A z → ∀ i∈K, ∀ j∈K, i≠j → A (sw z i j)) : A y := by
  induction K using Finset.induction_on generalizing x with
  | empty => exact (show x=y from funext fun i => out _ (notMem_empty _)) ▸ base
  | @insert i U n ih =>
    have many : 0 < content (insert i U) x (y i) := by
      rw [same,content,sum_insert n]
      simp
    rw [content,sum_boole,Nat.cast_id] at many
    obtain ⟨j,hj⟩ := card_pos.mp many
    obtain ⟨m,e⟩ := mem_filter.mp hj
    let z := sw x i j
    have eq : z i=y i := (sw_left _ _ _).trans e
    have rel : content (insert i U) z = content (insert i U) x := by
      funext b
      exact (swap i j).sum_comp _ (fun p => if x p=b then 1 else 0)
        (by
          intro k h
          by_contra t
          exact h (swap_apply_of_ne_of_ne (fun r => t (r ▸ mem_insert_self _ _))
            (fun r => t (r.symm ▸ m))))
    have s : content U z = content U y := by
      funext b
      have g := congrFun (rel.trans same) b
      rw [content,content,sum_insert n,sum_insert n,eq] at g
      exact Nat.add_left_cancel g
    have o (k) (h : k∉U) : z k=y k := by
      by_cases a : k=i
      · rw [a,eq]
      have u : k ∉ insert i U := by simp [h,a]
      have l : k≠j := fun b => u (b.symm ▸ m)
      exact (sw_out x a l).trans (out _ u)
    have g : A z := by
      by_cases h : i=j
      · subst j;simpa [z,sw] using base
      exact step _ base _ (mem_insert_self _ _) _ m h
    exact ih s o g (fun w hw p hp q hq => step w hw p (mem_insert_of_mem hp) q (mem_insert_of_mem hq))

end
end Multislice
