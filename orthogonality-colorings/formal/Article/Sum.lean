import Article.Products

namespace OrthoColor
open Finset
open scoped symmDiff Matrix
noncomputable section
set_option maxHeartbeats 700000
variable {n d : ℕ}

def touching (i : Fin n) : Finset (Vertex n) :=
  univ.filter fun t => t.card = 2 ∧ i ∈ t

theorem touch_sum (i : Fin n) (z : Vertex n) (h : ∑ j, coord z j = 0) :
    ∑ t ∈ touching i, χ t z = -1 := by
  have e : ∑ j ∈ univ.erase i, coord z i * coord z j = ∑ t ∈ touching i, χ t z := by
    refine sum_bij (fun j _ => ({i,j}:Vertex n)) ?_ ?_ ?_ ?_
    · intro j hj
      have ne := (mem_erase.mp hj).1.symm
      simp [touching,card_pair ne]
    · intro j hj k _ he
      have m : j ∈ ({i,k}:Vertex n) := he ▸ (by simp : j ∈ ({i,j}:Vertex n))
      exact mem_singleton.mp ((mem_insert.mp m).resolve_left (mem_erase.mp hj).1)
    · intro t ht
      obtain ⟨e,g⟩ := (mem_filter.mp ht).2
      obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp e
      rcases mem_insert.mp g with rfl|g
      · exact ⟨b,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,rfl⟩
      obtain rfl := mem_singleton.mp g
      exact ⟨a,mem_erase.mpr ⟨ne,mem_univ _⟩,pair_comm i a⟩
    · exact fun j hj => (χ_pair z (mem_erase.mp hj).1.symm).symm
  rw [←e,←mul_sum]
  have hj := add_sum_erase univ (coord z) (mem_univ i)
  rw [h] at hj
  rw [eq_neg_of_add_eq_zero_right hj,mul_neg,coord_sq]

theorem touch_matrix (i : Fin n) (B : Op d) (z : Vertex n) (h : ∑ j, coord z j = 0) :
    ∑ t : Vertex n, χ t z • (if t.card = 2 ∧ i ∈ t then B else 0) = -B := by
  simp only [smul_ite,smul_zero,←sum_filter]
  rw [← sum_smul]
  change (∑ t ∈ touching i, χ t z) • B = _
  rw [touch_sum i z h,neg_one_smul]

namespace Solution
variable (S : Solution n d)

theorem squares (hn : 8 ≤ n) : ∃ B : Fin n → Op d,
    ∀ i j, i ≠ j → S.X i j * S.X i j = B i + B j := by
  obtain ⟨B,h⟩ := S.additive hn ∅
  exact ⟨B,fun i j ne => by simpa only [coeff,empty_diff,X] using h i j ne⟩

variable {S} {B : Fin n → Op d} (hs : ∀ i j, i ≠ j → S.X i j * S.X i j = B i + B j)
include hs

theorem constant (t : Vertex n) : coeff S.A ∅ t =
    (if t = ∅ then 1 else 0) + ∑ i, if t.card = 2 ∧ i ∈ t then B i else 0 := by
  rw [coeff,empty_diff]
  by_cases h : t = ∅
  · subst t
    simp [S.q.at_zero]
  rw [ite_eq_right h,zero_add]
  by_cases e : t.card = 2
  · obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp e
    rw [←sum_filter,show univ.filter (fun x => ({i,j}:Vertex n).card = 2 ∧ x ∈ ({i,j}:Vertex n)) =
      {i,j} by ext; simp [e],sum_pair ne]
    exact hs _ _ ne
  simp [e,S.q.sparse _ h e]

theorem total (dn : 2 ∣ n) : ∑ i, B i = 1 := by
  obtain ⟨z,hz⟩ := powersetCard_nonempty.mpr
    (show n/2 ≤ (univ:Vertex n).card by simp [Nat.div_le_self])
  have e := S.eqn ∅ z hz
  simp_rw [constant hs,smul_add,smul_sum] at e
  rw [sum_add_distrib,sum_comm (f:=fun t i => χ t z •
    (if t.card = 2 ∧ i ∈ t then B i else 0))] at e
  simp_rw [fun i => touch_matrix i (B i) z (balanced dn hz)] at e
  simp only [smul_ite,smul_zero,sum_ite_eq',mem_univ,↓reduceIte,χ_empty,one_smul,
    sum_neg_distrib,←sub_eq_add_neg,sub_eq_zero] at e
  exact e.symm

end Solution
end
end OrthoColor
