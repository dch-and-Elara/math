import Affine.BandChain
open Finset Matrix
open scoped BigOperators
namespace Affine.Band
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def hits (u : Cube ι) (L : Finset ι) := (sites u ∩ L).card
def row (T : Change ι) (j : ι) := univ.filter fun i => T (axis i) j ≠ 0

lemma hits_sum (u : Cube ι) (L : Finset ι) :
    hits u L = ∑ j ∈ L, if u j ≠ 0 then 1 else 0 := by
  have h : sites u ∩ L = L.filter (fun j => u j ≠ 0) := by ext; simp [and_comm]
  rw [hits,h,card_filter]

lemma hits_flip (x y : Cube ι) (L : Finset ι) :
    hits (x+y) L + 2*hits y (sites x ∩ L) = hits x L + hits y L := by
  have he : sites x ∩ L = L.filter (fun j => x j ≠ 0) := by ext; simp [and_comm]
  simp only [hits_sum,he,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases bit_cases (x j) with hx|hx <;> rcases bit_cases (y j) with hy|hy <;> simp [hx,hy]

lemma incidences (T : Change ι) (L : Finset ι) :
    ∑ i, hits (T (axis i)) L = ∑ j ∈ L, (row T j).card := by
  simp only [hits_sum,row,card_filter]
  rw [sum_comm]

lemma row_support (T : Change ι) (x : Cube ι) (j : ι) :
    T x j = ∑ i ∈ row T j, if i ∈ sites x then T (axis i) j else 0 := by
  calc
    _ = (∑ i ∈ sites x, T (axis i)) j := by rw [← map_sum,sum_axes]
    _ = _ := by
      rw [Finset.sum_apply,← sum_filter]
      symm
      apply sum_subset (fun _ hi => (mem_filter.mp hi).2)
      intro i hi hn
      by_contra h
      exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hi⟩)

lemma row_two (T : Change ι) (j : ι) (h : T (fun _ => 1) j = 0) : 2 ≤ (row T j).card := by
  by_contra! hn
  obtain ⟨x,hx⟩ := T.surjective (axis j)
  have hn0 : (row T j).Nonempty := by
    by_contra he
    have ht := row_support T x j
    simp [hx, not_nonempty_iff_eq_empty.mp he] at ht
  have hc := card_pos.mpr hn0
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (row T j).card = 1 by omega)
  have hm : i ∈ row T j := by simp [hi]
  have ht := row_support T (fun _ => 1) j
  exact (mem_filter.mp hm).2 (by simpa [hi,h,eq_comm] using ht)

lemma improve (T : Change ι) (L : Finset ι) (d : ℕ)
    (hsize : Fintype.card ι + 2*(d*(4*d)) < 2*L.card)
    (hrow : ∀ j ∈ L, 2 ≤ (row T j).card ∧ (row T j).card ≤ 4*d)
    (x : Cube ι) (hx : hits x L ≤ d) :
    ∃ i, hits x L + 2 ≤ hits (x+T (axis i)) L := by
  by_contra! hn
  let D := sites x ∩ L
  have hflip (i : ι) : hits (T (axis i)) L ≤ 1+2*hits (T (axis i)) D := by
    have h := hits_flip x (T (axis i)) L
    specialize hn i
    unfold D
    omega
  have hl : 2*L.card ≤ ∑ j ∈ L, (row T j).card := by
    simpa [mul_comm] using sum_le_sum (s:=L) (fun j hj => (hrow j hj).1)
  have hd : ∑ j ∈ D, (row T j).card ≤ d*(4*d) := by
    apply (sum_le_sum (s:=D) (fun j hj => (hrow j (mem_inter.mp hj).2).2)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hx
  have h := sum_le_sum (s:=univ) fun i _ => hflip i
  rw [incidences,sum_add_distrib,sum_const,smul_eq_mul,card_univ,mul_one,← mul_sum,
    incidences] at h
  omega

lemma light_set (T : Change ι) (A : Finset ι) {d : ℕ} (hd : 0 < d)
    (hb : ∀ i, wt (T (axis i)) ≤ d)
    (hn : 4*A.card + 16*d*d < Fintype.card ι) (ha : sites (T (fun _ => 1)) ⊆ A) :
    ∃ L : Finset ι, Disjoint L A ∧ Fintype.card ι + 2*(d*(4*d)) < 2*L.card ∧
      ∀ j ∈ L, 2 ≤ (row T j).card ∧ (row T j).card ≤ 4*d := by
  let H := univ.filter fun j => 4*d < (row T j).card
  let L := (A ∪ H)ᶜ
  have hH : H.card*4 ≤ Fintype.card ι := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ = ∑ _j ∈ H, 4*d := by simp [mul_assoc]
      _ ≤ ∑ j ∈ H, (row T j).card := sum_le_sum fun j hj => (mem_filter.mp hj).2.le
      _ = ∑ i, hits (T (axis i)) H := (incidences _ _).symm
      _ ≤ ∑ _i : ι, d := sum_le_sum fun i _ =>
        (card_le_card inter_subset_left).trans (hb i)
      _ = _ := by simp
  refine ⟨L,disjoint_left.mpr (fun j hj hj' => mem_compl.mp hj (mem_union_left _ hj')),?_,?_⟩
  · have h := card_compl_add_card (A ∪ H)
    have := card_union_le A H
    change L.card + _ = _ at h
    rw [show 2*(d*(4*d)) = 8*d*d by ring]
    rw [show 16*d*d = 2*(8*d*d) by ring] at hn
    omega
  · intro j hj
    have h := mem_compl.mp hj
    exact ⟨row_two T j (by
      by_contra he
      exact h (mem_union_left _ (ha (mem_sites.mpr he)))),
      le_of_not_gt fun ht => h (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ht⟩))⟩

#print axioms improve
#print axioms light_set

end
end Affine.Band
