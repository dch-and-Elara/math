import Article.Separation
import Article.Scalar

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

variable {v : V} {A : G.states} {p : G.states →ℝ}

def outside (A : G.states) := G.live \ A.val
def dist (A : G.states) (x : E→ℝ) := ∑ e∈outside A,x e
def deficit (p : G.states→ℝ) (A : G.states) := 1-p A
def away (A : G.states) (v : V) (x : E→ℝ) := ∑ e∈A.val \ G.star v,(1-x e)

omit [Fintype E] in
theorem deficit_eq (a : Prob p) (A : G.states) : deficit p A = ∑ i∈univ.erase A,p i := by
  rw [deficit,←a.total,←sum_erase_add _ _ (mem_univ A),add_sub_cancel_right]

omit [Fintype E] in
theorem missing (a : Prob p) {A : G.states} (e) (t : e∈A.val) :
    1-mean G.states p e ≤ deficit p A := by
  rw [line,deficit]
  exact sub_le_sub_left (single_le_sum (f:=p) (fun i _ => a.nonneg i)
    (mem_filter.mpr ⟨mem_univ _,t⟩)) _

omit [Fintype E] in
theorem new_small (a : Prob p) {A : G.states} (e) (t : e∉A.val) :
    mean G.states p e ≤ deficit p A := by
  rw [line,deficit_eq a]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => a.nonneg _)
  intro i hi
  exact mem_erase.mpr ⟨by rintro rfl;exact t (mem_filter.mp hi).2,mem_univ _⟩

omit [Fintype E] in
theorem outside_count (A M : G.states) :
    (M.val ∩ outside A).card=(M.val \ A.val).card := by
  have z := (G.valid M).1
  congr 1
  ext e
  simp only [outside,mem_inter,mem_sdiff]
  exact ⟨fun b => ⟨b.1,b.2.2⟩,fun b => ⟨b.1,z b.1,b.2⟩⟩

omit [Fintype E] in
theorem distance_formula (p : G.states→ℝ) (A : G.states) :
    dist A (mean G.states p) = ∑ j∈univ.erase A,p j*((j.val \ A.val).card:ℝ) := by
  rw [dist,mean_sum,←sum_erase_add _ _ (mem_univ A)]
  simp [outside_count]

omit [Fintype E] in
theorem twice (s : G.Simple) (a : Prob p) (A : G.states) :
    2*deficit p A ≤ dist A (mean G.states p) := by
  rw [distance_formula,deficit_eq a,Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  have t := s.apart (G.valid j) (G.valid A) (fun h => (mem_erase.mp hj).1 (Subtype.ext h))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast t) (a.nonneg j)

theorem live_sum (h : G.Poly x) (A : G.states) : ∑ e∈G.live,x e = A.val.card := by
  rw [sum_subset (subset_univ _) (fun e _ a => h.dead e a)]
  have i := h.total
  rw [G.size (G.valid A),Nat.cast_mul,Nat.cast_ofNat] at i
  linarith

theorem old (h : G.Poly x) (A : G.states) : ∑ e∈A.val,(1-x e) = dist A x := by
  have q := sum_sdiff (G.valid A).1 (f:=x)
  rw [live_sum h A] at q
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  unfold dist outside;linarith

theorem new_eq (h : G.Poly x) (A : G.states) (k : v∈G.verts) :
    ∑ e∈outside A \ G.star v,x e = away A v x := by
  have z : outside A \ G.star v = G.live \ (A.val ∪ G.star v) := by ext;simp [outside];tauto
  have j : A.val \ G.star v = (A.val ∪ G.star v) \ G.star v := by ext;simp
  have m := sum_sdiff (union_subset (G.valid A).1 (G.star_sub k)) (f:=x)
  have n := sum_sdiff (show G.star v⊆A.val∪G.star v from subset_union_right) (f:=x)
  rw [live_sum h A] at m
  rw [←j,h.degree _ k] at n
  have r := card_sdiff_add_card_inter A.val (G.star v)
  rw [(G.valid A).2 _ k] at r
  have b : ((A.val \ G.star v).card:ℝ) + 1=A.val.card := by exact_mod_cast r
  rw [z,away,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith

theorem away_min (a : Prob p) (A : G.states) (k : v∈G.verts) :
    dist A (mean G.states p)-deficit p A ≤ away A v (mean G.states p) := by
  have q := sum_sdiff (show A.val ∩ G.star v⊆A.val from inter_subset_left)
    (f:=fun e => 1-mean G.states p e)
  have h : A.val \ (A.val ∩ G.star v)=A.val \ G.star v := by ext;simp
  obtain ⟨e,t⟩ := card_eq_one.mp ((G.valid A).2 v k)
  have u := missing a e (mem_inter.mp (show e∈A.val ∩ G.star v by rw [t];simp)).1
  rw [h,t,sum_singleton,old (necessary ⟨_,a,rfl⟩) A] at q
  unfold away;linarith

end Net
end
end MatchingEntropy
