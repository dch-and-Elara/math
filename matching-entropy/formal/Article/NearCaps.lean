import Article.Degrees
import Article.CapEntropy

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

variable {v : V} {A : G.states} {p : G.states →ℝ}

omit [Fintype E] in
theorem Simple.fifteen (s : G.Simple) (u : G.verts.card=6) (A : G.states) :
    (outside A).card ≤ 12 := by
  have m := G.degree_sum (s:=G.live) Subset.rfl
  have j := sum_le_sum (s:=G.verts) (fun v hv => s.degree hv)
  simp only [u,sum_const,smul_eq_mul] at j
  have d : ∑ v∈G.verts,(G.live∩G.star v).card = ∑ v∈G.verts,(G.star v).card :=
    sum_congr rfl fun v hv => by rw [inter_eq_right.mpr (G.star_sub hv)]
  rw [d] at m
  have k := G.size (G.valid A)
  unfold outside;rw [card_sdiff_of_subset (G.valid A).1];omega

theorem cap_ineq (s : G.Simple) (k : v∈G.verts) (a : Prob p) (A : G.states)
    {r : ℝ} (b : (∑ e∈outside A,excess (deficit p A) (mean G.states p e)) -
      tailInfo p A ≤ dist A (mean G.states p)*r) :
    let d := deficit p A
    let y := mean G.states p
    let u := dist A y
    let L := -Real.log d+1-d
    u/2*L ≤ G.W v y ∧ G.D y ≤ G.W v y+u*(r+d) := by
  dsimp only
  have t := twice s a A
  have h : 0 ≤ -Real.log (deficit p A)+1-deficit p A := by
    have m : 0≤deficit p A := sub_nonneg.mpr (a.le_one _)
    have n : deficit p A≤1 := sub_le_self _ (a.nonneg _)
    linarith [Real.log_nonpos m n]
  have z := (mul_le_mul_of_nonneg_right (away_min a A k) h).trans (W_lower a A k)
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) h).trans z,by
    linarith [coarse_D a A]⟩

omit [Fintype E] in
theorem off_sum (a : Prob p) (A : G.states) {t : ℝ}
    (m : (outside A).card ≤ 2*t) (b : 0<t) (s : G.Simple) :
    ∑ e∈outside A,excess (deficit p A) (mean G.states p e) ≤
      dist A (mean G.states p)*Real.log t := by
  have h := marginals (x:=mean G.states p) (S:=G.states) ⟨p,a,rfl⟩
  have z : 0 ≤ deficit p A := sub_nonneg.mpr (a.le_one A)
  rcases z.eq_or_lt with d|d
  · have r (e) (he : e∈outside A) : mean G.states p e=0 :=
      le_antisymm ((new_small a e (mem_sdiff.mp he).2).trans_eq d.symm) (h e).1
    rw [dist,sum_eq_zero (fun e he => by rw [r e he,excess,zero_mul]),sum_eq_zero r,zero_mul]
  apply excess_bound (fun e => (h e).1) d b
  have g := mul_le_mul_of_nonneg_right m d.le
  have r := mul_le_mul_of_nonneg_left (twice s a A) b.le
  unfold dist at r
  linarith

theorem cap_six (s : G.Simple) (k : v∈G.verts) (a : Prob p) (A : G.states)
    (n : G.verts.card=6) :
    let d := deficit p A
    let y := mean G.states p
    let u := dist A y
    let L := -Real.log d+1-d
    u/2*L ≤ G.W v y ∧ G.D y ≤ G.W v y+u*(6/5+d) := by
  have m : ((outside A).card:ℝ)≤2*6 := by
    exact_mod_cast (show (outside A).card ≤ 2*6 from s.fifteen n A)
  have b := off_sum a A m (by norm_num) s
  have g := twice s a A
  have h : 0≤deficit p A := sub_nonneg.mpr (a.le_one A)
  have r := mul_le_mul_of_nonneg_left log6.le
    (show 0≤dist A (mean G.states p) by linarith)
  exact cap_ineq s k a A (r:=6/5) (by linarith [three_read n a A])

end Net
end
end MatchingEntropy
