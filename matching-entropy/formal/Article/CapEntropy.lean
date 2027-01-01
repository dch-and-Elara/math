import Article.OffCaps

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

variable {v : V} {A : G.states} {p : G.states →ℝ}

def tailInfo (p : G.states→ℝ) (A : G.states) :=
  ∑ j∈univ.erase A,excess (deficit p A) (p j)

omit [Fintype E] in
theorem tail_nn (a : Prob p) (A : G.states) : 0≤tailInfo p A := by
  apply sum_nonneg
  intro j h
  exact excess_nn (a.nonneg _) ((deficit_eq a A).symm ▸
    single_le_sum (f:=p) (fun _ _ => a.nonneg _) h)

omit [Fintype E] in
theorem tail_bound (a : Prob p) (A : G.states) :
    deficit p A*(-Real.log (deficit p A)) + tailInfo p A +
      deficit p A*(1-deficit p A) ≤ entropy p := by
  let d := deficit p A
  have m : ∑ j∈univ.erase A,F (p j) = d * (-Real.log d) + tailInfo p A := by
    conv_lhs => arg 2;ext j;rw [excess_id d]
    rw [sum_add_distrib,←sum_mul,←deficit_eq a];rfl
  have k := sum_erase_add univ (fun j => F (p j)) (mem_univ A)
  rw [m] at k
  change d*(-Real.log d) + tailInfo p A + d*(1-d) ≤ ∑ j,F (p j)
  rw [←k];apply add_le_add_right
  simpa [d,deficit,mul_comm] using F_low (a.nonneg A)

omit [Fintype E] in
theorem three_read (u : G.verts.card=6) (a : Prob p) (A : G.states) :
    (∑ e∈outside A,excess (deficit p A) (mean G.states p e)) ≤ 3*tailInfo p A := by
  let d := deficit p A
  let x := mean G.states p
  let g := fun e => Real.log d-Real.log (x e)
  have q : ∑ e∈outside A,excess d (x e) =
      ∑ j : G.states, ∑ e∈j.val ∩ outside A,p j*g e := by
    change ∑ e∈outside A,mean G.states p e*g e = _
    simp only [line,sum_mul,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [inter_comm,←filter_mem_eq_inter,sum_filter]
    simp only [ite_mul,zero_mul]
  rw [q,←sum_erase_add _ _ (mem_univ A)]
  have z : A.val ∩ outside A = ∅ := by ext;simp [outside]
  rw [z,sum_empty,add_zero,tailInfo,Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  have t : p j ≤ d := by
    unfold d;rw [deficit_eq a]
    exact single_le_sum (f:=p) (fun _ _ => a.nonneg _) hj
  have y : ((j.val ∩ outside A).card:ℝ) ≤ 3 := by
    have i := G.size (G.valid j)
    have m := card_le_card (show j.val ∩ outside A⊆j.val from inter_subset_left)
    exact_mod_cast (show (j.val∩outside A).card≤3 by omega)
  have r := mul_le_mul_of_nonneg_right y (excess_nn (a.nonneg j) t)
  refine le_trans ?_ r
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro e he
  rcases (a.nonneg j).eq_or_lt with h|h
  · simp [excess,←h]
  have w : p j ≤ x e := by
    unfold x;rw [line]
    exact single_le_sum (f:=p) (fun _ _ => a.nonneg _)
      (mem_filter.mpr ⟨mem_univ _,(mem_inter.mp he).1⟩)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log h w) _) h.le

theorem coarse_D (a : Prob p) (A : G.states) :
    G.D (mean G.states p) ≤
      (dist A (mean G.states p) - deficit p A)*(-Real.log (deficit p A)) +
      dist A (mean G.states p) - deficit p A * (1-deficit p A) +
      (∑ e∈outside A,excess (deficit p A) (mean G.states p e)) - tailInfo p A := by
  let d := deficit p A
  let y := mean G.states p
  have h : G.Poly y := necessary ⟨p,a,rfl⟩
  have f : ∑ e∈A.val,F (y e) ≤ dist A y :=
    (sum_le_sum (fun e _ => F_high (h.nn e))).trans_eq (old h A)
  have z : ∑ e∈outside A,F (y e) + ∑ e∈A.val,F (y e)=Fsum y := by
    simpa [Fsum] using partition h A F f0 ∅
  have r : ∑ e∈outside A,F (y e)=dist A y * (-Real.log d)+∑ e∈outside A,excess d (y e) := by
    conv_lhs => arg 2;ext e;rw [excess_id d]
    rw [sum_add_distrib,←sum_mul];rfl
  rw [r] at z
  have i := (tail_bound a A).trans (below _ a)
  unfold D;unfold y d at *
  linarith

end Net
end
end MatchingEntropy
