import Article.Distance

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

variable {v : V} {A : G.states} {p : G.states →ℝ}

theorem W_max (h : G.Poly x) (k : v∈G.verts) :
    G.W v x ≤ G.verts.card/2-1 := by
  refine (sum_le_sum (s:=univ.filter fun e => e∉G.star v)
    (fun e _ => B_high (h.one e))).trans ?_
  have r := sum_filter_add_sum_filter_not (s:=univ) (fun e => e∈G.star v) x
  rw [filter_mem_eq_inter,univ_inter,h.degree _ k] at r
  linarith [h.total]

theorem near_one (s : G.Simple) (h : x∈hull G.states) (k : v∈G.verts) :
    ∃ A : G.states, dist A x ≤ 2 * G.W v x := by
  have n := necessary h
  obtain ⟨p,a,rfl⟩ := h
  let y := mean G.states p
  let g := fun e => if e∉G.star v then 1-y e else 0
  have b (A : G.states) : away A v y=∑ e∈A.val,g e := by
    simp only [g,←sum_filter]
    rw [away];congr 1;ext;simp
  have d : ∑ i,p i * away i v y ≤ G.W v y := by
    simp only [b]
    rw [read_scores p g,W,sum_filter]
    apply sum_le_sum
    intro e _
    change y e * g e ≤ _
    unfold g
    split
    · exact B_low (n.one e)
    rw [mul_zero]
  by_contra! r
  obtain ⟨i,hi⟩ := a.exists
  have f (j : G.states) : G.W v y < away j v y := by
    have m := twice s a j
    have w := away_min a j k
    unfold y;linarith [r j]
  have m := sum_lt_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (f j).le (a.nonneg j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (f i) ((a.nonneg i).lt_of_ne hi.symm)⟩
  rw [←sum_mul,a.total,one_mul] at m
  exact m.not_ge d

theorem partition (h : G.Poly x) (A : G.states) (f : ℝ→ℝ) (z : f 0=0) (T : Finset E) :
    ∑ e∈outside A \ T,f (x e) + ∑ e∈A.val \ T,f (x e) =
      ∑ e with e∉T,f (x e) := by
  have b : outside A \ T=(G.live \ T) \ (A.val \ T) := by ext;simp [outside];tauto
  rw [b,sum_sdiff (sdiff_subset_sdiff (G.valid A).1 Subset.rfl)]
  apply sum_subset
  · exact fun e he => mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩
  intro e he g
  rw [h.dead e (fun u => g (mem_sdiff.mpr ⟨u,(mem_filter.mp he).2⟩)),z]

theorem W_lower (a : Prob p) (A : G.states) (k : v∈G.verts) :
    away A v (mean G.states p)*(-Real.log (deficit p A) + 1-deficit p A)
      ≤ G.W v (mean G.states p) := by
  have h := necessary (G:=G) (x:=mean G.states p) ⟨p,a,rfl⟩
  let d := deficit p A
  let y := mean G.states p
  have m : away A v y*(-Real.log d) ≤ ∑ e∈A.val \ G.star v,B (y e) := by
    rw [away,sum_mul]
    apply sum_le_sum
    intro e he
    rw [B_eq,excess_id d]
    exact le_add_of_nonneg_right (excess_nn (sub_nonneg.mpr (h.one e))
      (missing a e (mem_sdiff.mp he).1))
  have r : away A v y*(1-d) ≤ ∑ e∈outside A \ G.star v,B (y e) := by
    rw [←new_eq h A k,sum_mul]
    apply sum_le_sum
    intro e he
    have w := new_small a e (A:=A) (mem_sdiff.mp (mem_sdiff.mp he).1).2
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left w (1:ℝ)) (h.nn e)).trans (B_low (h.one e))
  have g : ∑ e∈outside A \ G.star v,B (y e) + ∑ e∈A.val \ G.star v,B (y e) =
      G.W v y := partition h _ _ b0 _
  change away A v y*(-Real.log d + 1-d) ≤ G.W v y
  rw [←g];linarith

end Net
end
end MatchingEntropy
