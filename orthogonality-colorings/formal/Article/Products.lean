import Article.Decompose

namespace OrthoColor
open Finset
open scoped symmDiff Matrix
noncomputable section
set_option maxHeartbeats 750000
variable {n d : ℕ} {i j k l : Fin n}

theorem pair_diff (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ({i,j} : Vertex n) ∆ {i,k} = {j,k} := by
  rw [pair_comm i j,←flip_pair ij.symm,←flip_pair ik,←symmDiff_assoc,diff_twice,flip_pair jk]

theorem pair_out {s : Vertex n} (i j : Fin n) (hi : i ∉ s) (hj : j ∉ s) (ne : i ≠ j) :
    (s ∆ {i,j}).card = s.card + 2 := by
  have hd : Disjoint s {i,j} := by
    rw [disjoint_left]
    intro z hz h
    rcases mem_insert.mp h with rfl|e
    · exact hi hz
    exact hj ((mem_singleton.mp e) ▸ hz)
  rw [symmDiff_eq_union hd,card_union_of_disjoint hd,card_pair ne]

namespace Solution
variable (S : Solution n d)

def X (i j : Fin n) := S.A {i,j}
theorem sym (i j : Fin n) : S.X i j = S.X j i := by rw [X,X,pair_comm]
theorem herm (i j : Fin n) : (S.X i j)ᴴ = S.X i j := S.q.herm _

theorem vanish (t : Vertex n) (h : 2 < t.card) : S.A t = 0 :=
  S.q.sparse t (by rintro rfl;simp at h) h.ne'

theorem four_vanish (hn : 8 ≤ n) {s : Vertex n} (hs : s.card = 4)
    (i j : Fin n) (ne : i ≠ j) : coeff S.A s {i,j} = 0 := by
  obtain ⟨B,hB⟩ := S.additive hn s
  have one (u v : Fin n) (h : u ∉ s) (e : u ≠ v) : B u + B v = 0 := by
    have large : 2 < (s ∆ {u,v}).card := by
      by_contra! le
      have sub : s ⊆ (s ∆ {u,v}) ∪ {u,v} := by
        intro t ht
        simp [ht]
      have eq := eq_of_subset_of_card_le sub ((card_union_le _ _).trans (by rw [card_pair e,hs];omega))
      exact h (eq.symm ▸ (mem_union_right _ (mem_insert_self _ _)))
    rw [←hB u v e,coeff,S.vanish _ large,zero_mul]
  have off (u) (hu : u ∉ s) : B u = 0 :=
    outside_zero hn s hs.le B (fun a b ha _ => one a b ha) u hu
  have all (u) : B u = 0 := by
    obtain ⟨v,_,e⟩ := exists_mem_notMem_of_card_lt_card (s:=insert u s) (t:=univ)
      ((card_insert_le _ _).trans_lt (by rw [card_univ,Fintype.card_fin];omega))
    simp only [mem_insert,not_or] at e
    have h := one v u e.2 e.1
    rwa [off v e.2,zero_add] at h
  rw [hB _ _ ne,all,all,zero_add]

theorem disjoint (hn : 8 ≤ n) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    S.X i j * S.X k l = 0 := by
  have h : (({i,j}:Vertex n) ∆ {k,l}).card = 4 := by
    rw [pair_out k l (by simp [ik.symm,jk.symm]) (by simp [il.symm,jl.symm]) kl,card_pair ij]
  have e := S.four_vanish hn h k l kl
  rw [coeff,diff_twice] at e
  exact e

theorem triple (hn : 8 ≤ n) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    S.X i k * S.X j k + S.X j k * S.X i k = S.X i j := by
  obtain ⟨B,hB⟩ := S.additive hn {i,j}
  have vanish (u v : Fin n) (hi : u ∉ ({i,j}:Vertex n)) (hj : v ∉ ({i,j}:Vertex n)) (e : u ≠ v) :
      B u+B v = 0 := by
    rw [←hB u v e,coeff,S.vanish _ (by rw [pair_out u v hi hj e,card_pair ij];decide),zero_mul]
  have bk := outside_zero hn {i,j} (by rw [card_pair ij];decide) B vanish k
    (by simp [ik.symm,jk.symm])
  have a := hB i k ik
  have b := hB j k jk
  have c := hB i j ij
  rw [coeff,pair_diff ij ik jk,bk,add_zero] at a
  rw [coeff,pair_comm i j,pair_diff ij.symm jk ik,bk,add_zero] at b
  rw [coeff,square_diff,S.q.at_zero,one_mul] at c
  rw [X,X,X,a,b,c,add_comm]

end Solution
end
end OrthoColor
