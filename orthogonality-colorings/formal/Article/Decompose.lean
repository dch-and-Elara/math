import Article.Rectangle

namespace OrthoColor
open Finset
open scoped Matrix symmDiff
noncomputable section
set_option maxHeartbeats 700000
variable {n d : ℕ}

theorem fresh (hn : 8 ≤ n) (a b c e f : Fin n) :
    ∃ j : Fin n, j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ e ∧ j ≠ f := by
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (s:=({a,b,c,e,f}:Vertex n)) (t:=univ)
    (card_le_five.trans_lt (by rw [card_univ,Fintype.card_fin];omega))
  exact ⟨j,by simpa only [mem_insert,mem_singleton,not_or] using hj⟩

def tri (F : Vertex n → Op d) (i j k : Fin n) :=
  (1/2:ℝ) • (F {i,j} + F {i,k} - F {j,k})

theorem tri_swap (F : Vertex n → Op d) (i j k : Fin n) : tri F i j k = tri F i k j := by
  rw [tri,tri,pair_comm j k,add_comm (F {i,j})]

theorem additive_decomp (hn : 8 ≤ n) (F : Vertex n → Op d)
    (h : ∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
       F {i,k} + F {j,l} = F {i,l} + F {j,k}) :
    ∃ B : Fin n → Op d, ∀ i j, i ≠ j → F {i,j} = B i + B j := by
  have replace (i j k l : Fin n) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
      (jk : j ≠ k) (jl : j ≠ l) : tri F i j k = tri F i j l := by
    by_cases e : k = l
    · rw [e]
    have eq := h i j k l ij ik il jk jl e
    have eq' : F {i,k} - F {j,k} = F {i,l} - F {j,l} :=
      sub_eq_sub_iff_add_eq_add.mpr eq
    rw [tri,tri,add_sub_assoc,add_sub_assoc,eq']
  have any (i : Fin n) : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    obtain ⟨j,ji,_⟩ := fresh hn i i i i i
    obtain ⟨k,ki,kj,_⟩ := fresh hn i j i i i
    exact ⟨j,k,ji.symm,ki.symm,kj.symm⟩
  choose u v hu hv huv using any
  let B := fun i => tri F i (u i) (v i)
  have spec (i j k : Fin n) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      B i = tri F i j k := by
    obtain ⟨w,wi,wu,wv,wj,wk⟩ := fresh hn i (u i) (v i) j k
    unfold B
    rw [replace _ _ _ w (hu i) (hv i) wi.symm (huv i) wu.symm,tri_swap F i (u i) w,
      replace _ _ _ j wi.symm (hu i) ij wu wj,tri_swap F i w j,
      replace _ _ _ k ij wi.symm ik wj.symm jk]
  refine ⟨B,fun i j ij => ?_⟩
  obtain ⟨k,ki,kj,_⟩ := fresh hn i j i i j
  rw [spec i j k ij ki.symm kj.symm,spec j i k ij.symm kj.symm ki.symm,
    tri,tri,pair_comm j i]
  module

theorem Solution.additive (S : Solution n d) (hn : 8 ≤ n) (s : Vertex n) :
    ∃ B : Fin n → Op d, ∀ i j, i ≠ j → coeff S.A s {i,j} = B i + B j := by
  apply additive_decomp hn
  intro i j k l
  apply rectangle hn
  · intro t ht h
    rw [coeff,S.q.sparse t ht h,mul_zero]
  · exact S.eqn s

theorem triple_zero {x y z : Op d} (a : x+y = 0) (b : x+z = 0) (c : y+z = 0) : x = 0 := by
  calc x = (1/2:ℝ) • ((x+y)+(x+z)-(y+z)) := by module
       _ = 0 := by rw [a,b,c,zero_add,sub_zero,smul_zero]

theorem outside_zero (hn : 8 ≤ n) (s : Vertex n) (hs : s.card ≤ 4) (B : Fin n → Op d)
    (h : ∀ j k, j ∉ s → k ∉ s → j ≠ k → B j + B k = 0) (i : Fin n) (hi : i ∉ s) : B i = 0 := by
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card (s:=insert i s) (t:=univ)
    ((card_insert_le _ _).trans_lt (by rw [card_univ,Fintype.card_fin];omega))
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card (s:=insert i (insert j s)) (t:=univ)
    ((card_insert_le _ _).trans_lt (by rw [card_univ,Fintype.card_fin];have := card_insert_le j s;omega))
  simp only [mem_insert,not_or] at hj hk
  exact triple_zero (h _ _ hi hj.2 (Ne.symm hj.1)) (h _ _ hi hk.2.2 (Ne.symm hk.1)) (h _ _ hj.2 hk.2.2 (Ne.symm hk.2.1))

end
end OrthoColor
