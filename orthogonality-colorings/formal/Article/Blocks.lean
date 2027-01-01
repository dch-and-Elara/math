import Article.Sum

namespace OrthoColor
open Finset
open scoped Matrix ComplexOrder
noncomputable section
set_option maxHeartbeats 870000
variable {n d : ℕ} {i j k : Fin n}

structure Blocks (S : Solution n d) (Q : Fin n → Op d) : Prop where
  square : ∀ i j, i ≠ j → S.X i j * S.X i j = Q i + Q j
  total : ∑ i, Q i = 1
  orth : ∀ i j, i ≠ j → Q i * Q j = 0
  herm : ∀ i, (Q i)ᴴ = Q i

theorem Solution.blocks (S : Solution n d) (dn : 2 ∣ n) (hn : 8 ≤ n) :
    ∃ Q, Blocks S Q := by
  obtain ⟨Q,hQ⟩ := S.squares hn
  have cross (i j k l) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
      (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) : (Q i + Q j) * (Q k + Q l) = 0 := by
    rw [←hQ i j ij,←hQ k l kl,mul_assoc,←mul_assoc (S.X i j) (S.X k l),
      S.disjoint hn ij ik il jk jl kl,zero_mul,mul_zero]
  have two (i j k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : (Q i + Q j) * Q k = 0 := by
    refine outside_zero hn {i,j} (by rw [card_pair ij];decide)
      (fun a => (Q i + Q j)*Q a) ?_ k (by simp [ik.symm,jk.symm])
    intro a b ha hb ab
    simp only [mem_insert,mem_singleton,not_or] at ha hb
    rw [←mul_add]
    exact cross i j a b ij (Ne.symm ha.1) (Ne.symm hb.1) (Ne.symm ha.2) (Ne.symm hb.2) ab
  refine ⟨Q,hQ,Solution.total hQ dn,?_,?_⟩
  · intro i j ne
    refine outside_zero hn {j} (by simp) (fun a => Q a * Q j) ?_ i (by simp [ne])
    intro a b ha hb ab
    rw [←add_mul]
    exact two _ _ _ ab (by simpa using ha) (by simpa using hb)
  · intro i
    apply sub_eq_zero.mp
    refine outside_zero hn ∅ (by simp) (fun a => (Q a)ᴴ - Q a) ?_ i (by simp)
    intro a b _ _ ab
    rw [sub_add_sub_comm,← Matrix.conjTranspose_add,←hQ _ _ ab,
      Matrix.conjTranspose_mul,S.herm,sub_self]

namespace Blocks
variable {S : Solution n d} {Q : Fin n → Op d} (H : Blocks S Q)

include H

theorem idem (i) : Q i * Q i = Q i := by
  calc
    Q i * Q i = ∑ j, Q i * Q j := by
      symm
      exact sum_eq_single_of_mem i (mem_univ _) fun j _ ne => H.orth _ _ ne.symm
    _ = Q i := by rw [←Finset.mul_sum,H.total,mul_one]

theorem away (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : S.X i j * Q k = 0 := by
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [Matrix.conjTranspose_mul,S.herm,mul_assoc,←mul_assoc (S.X i j),H.square _ _ ij,
    add_mul,H.orth _ _ ik,H.orth _ _ jk,zero_add,mul_zero]

theorem away_left (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : Q k * S.X i j = 0 := by
  have h := congrArg Matrix.conjTranspose (H.away ij ik jk)
  rwa [Matrix.conjTranspose_mul,H.herm,S.herm,Matrix.conjTranspose_zero] at h

theorem support (ij : i ≠ j) : S.X i j * (Q i + Q j) = S.X i j := by
  calc
    S.X i j * (Q i + Q j) = ∑ k ∈ ({i,j}:Vertex n), S.X i j * Q k := by
      rw [sum_pair ij,mul_add]
    _ = ∑ k, S.X i j * Q k := by
      apply sum_subset (subset_univ _)
      intro k _ hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      exact H.away ij (Ne.symm hk.1) (Ne.symm hk.2)
    _ = S.X i j := by rw [←Finset.mul_sum,H.total,mul_one]

theorem left_support (ij : i ≠ j) : (Q i + Q j) * S.X i j = S.X i j := by
  rw [← H.square i j ij,mul_assoc,H.square i j ij,H.support ij]

theorem diag (hn : 8 ≤ n) (ij : i ≠ j) : Q i * S.X i j * Q i = 0 := by
  obtain ⟨k,ki,kj,_⟩ := fresh hn i j i i j
  rw [←S.triple hn ij ki.symm kj.symm,mul_add,add_mul,
    ←mul_assoc (Q i) (S.X j k),H.away_left kj.symm ij.symm ki,zero_mul,zero_mul,
    mul_assoc,mul_assoc,H.away kj.symm ij.symm ki,mul_zero,mul_zero,add_zero]

end Blocks
end
end OrthoColor
