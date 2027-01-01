import Article.Walk

namespace OrthoColor
open Finset
open scoped symmDiff
noncomputable section
set_option maxHeartbeats 700000
variable {n : ℕ} {i j k l : Fin n}

theorem flip_pair (h : i ≠ j) : ({i} : Vertex n) ∆ {j} = {i,j} := by
  rw [symmDiff_eq_union (by simp [h])]
  simp

theorem flip_bal {z : Vertex n} (hz : z ∈ bal n) (hi : i ∈ z) (hj : j ∉ z) :
    z ∆ {i,j} ∈ bal n := by
  have ne : i ≠ j := by rintro rfl;contradiction
  have nj : j ∉ z.erase i := fun h => hj (mem_of_mem_erase h)
  rw [←flip_pair ne,←symmDiff_assoc,diff_in z hi,diff_out _ nj]
  exact mem_powersetCard.mpr ⟨subset_univ _,by
    rw [card_insert_of_notMem nj,card_erase_add_one hi,(mem_powersetCard.mp hz).2]⟩

theorem pattern (hn : 8 ≤ n) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ∃ z ∈ bal n, i ∈ z ∧ j ∉ z ∧ k ∈ z ∧ l ∉ z := by
  let u : Vertex n := {i,j,k,l}
  have c : u.card = 4 := by simp [u,ij,ik,il,jk,jl,kl]
  obtain ⟨v,hv,cv⟩ := exists_subset_card_eq (s:=uᶜ) (n:=n/2-2)
    (by rw [card_compl,Fintype.card_fin,c];omega)
  have disj (a) (h : a ∈ u) : a ∉ v := fun x => mem_compl.mp (hv x) h
  have hi := disj i (by simp [u])
  have hj := disj j (by simp [u])
  have hk := disj k (by simp [u])
  have hl := disj l (by simp [u])
  refine ⟨insert i (insert k v),mem_powersetCard.mpr ⟨subset_univ _,?_⟩,by simp,
    by simp [hj,ij.symm,jk],by simp,by simp [hl,il.symm,kl.symm]⟩
  rw [card_insert_of_notMem (by simp [ik,hi]),card_insert_of_notMem hk,cv]
  omega

theorem hit (ij : i ≠ j) {s : Vertex n} (h : χ s {i,j} ≠ 1) : i ∈ s ∨ j ∈ s := by
  by_contra! e
  rw [χ_symm,χ_pair s ij,coord,coord,ite_eq_right e.1,ite_eq_right e.2,one_mul] at h
  exact h rfl

def cross (i j k l : Fin n) : Finset (Vertex n) := {{i,k},{i,l},{j,k},{j,l}}

theorem cross_mem (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    {s : Vertex n} (h : s.card = 2) (a : χ s {i,j} ≠ 1) (b : χ s {k,l} ≠ 1) :
    s ∈ cross i j k l := by
  have e {x y : Fin n} (ne : x ≠ y) (hx : x ∈ s) (hy : y ∈ s) : s = {x,y} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) (by rw [h,card_pair ne])
  rcases hit ij a with u|u <;> rcases hit kl b with v|v
  · simp [e ik u v,cross]
  · simp [e il u v,cross]
  · simp [e jk u v,cross]
  · simp [e jl u v,cross]

end
end OrthoColor
