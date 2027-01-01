import Article.Family

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

open Filter Set
variable (S : Family E)

theorem improve {x : E→ℝ} (hx : x∈hull S) {r : ℝ} (h : r < H S x)
    {p : S→ℝ} (hp : Prob p) (e : mean S p=x) :
    ∀ᶠ q in 𝓝 p, Prob q → r < H S (mean S q) := by
  obtain ⟨a,w,m,g⟩ := attains S hx
  let f (t : ℝ) := p + (1-t) • (a-p)
  have z : f 0 = a := by unfold f;simp
  have fc : Continuous f := by unfold f;fun_prop
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), r < entropy (f t) := by
    have c : Continuous (fun t => entropy (f t)) := entropy_cont.comp fc
    exact (c.continuousWithinAt (x:=0)).eventually (Ioi_mem_nhds (by dsimp only;rwa [z,g]))
  obtain ⟨t,v,t0,t1⟩ := (near.and ((show ∀ᶠ t in 𝓝[>] (0:ℝ),0 < t from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))))).exists
  change (0:ℝ)<t at t0
  change t<1 at t1
  let F := fun q : S→ℝ => q + (1-t) • (a-p)
  have pos : ∀ᶠ q in 𝓝 p, ∀ j : S, 0 ≤ q j → 0 ≤ F q j := by
    apply eventually_all.mpr
    intro j
    have nn := w.nonneg j
    rcases (hp.nonneg j).eq_or_lt with y|y
    · apply Eventually.of_forall
      intro q b
      simp only [F,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,←y,sub_zero]
      exact add_nonneg b (mul_nonneg (by linarith) nn)
    have ph : 0 < F p j := by
      simp only [F,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr t1.le) nn]
    have c : Continuous fun q => F q j := by unfold F;fun_prop
    filter_upwards [c.continuousAt.eventually (Ioi_mem_nhds ph)] with q hq _
    exact (show 0 < F q j from hq).le
  have cont : Continuous (fun q => entropy (F q)) := entropy_cont.comp (by unfold F;fun_prop)
  filter_upwards [pos,cont.continuousAt.eventually (Ioi_mem_nhds
      (show r < entropy (F p) from v))] with q nn y b
  have M : mean S (F q) = mean S q := by
    unfold F
    rw [map_add,map_smul,map_sub,e,m,sub_self,smul_zero,add_zero]
  have u : Prob (F q) := by
    refine ⟨fun j => nn j (b.nonneg j),?_⟩
    simp only [F,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
      sum_add_distrib,←Finset.mul_sum,sum_sub_distrib,w.total,hp.total,b.total]
    ring
  exact lt_of_lt_of_le y ((below _ u).trans_eq (congrArg _ M))

theorem continuous : ContinuousOn (H S) (hull S) := by
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let bad := {p : S→ℝ | Prob p ∧ H S (mean S p) ≤ a}
    have k : IsCompact (closure bad) :=
      simplex.of_isClosed_subset isClosed_closure (closure_minimal (fun _ h => h.1) simplex.isClosed)
    have miss : x ∉ mean S '' closure bad := by
      rintro ⟨p,m,e⟩
      have h := closure_minimal (show bad ⊆ {p | Prob p} from fun _ h => h.1) simplex.isClosed m
      have t := improve S hx ha h e
      obtain ⟨q,hq,y⟩ := mem_closure_iff_frequently.mp m |>.and_eventually t |>.exists
      exact (y hq.1).not_ge hq.2
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((k.image (mean S).continuous_of_finiteDimensional).isClosed.isOpen_compl.mem_nhds miss),
      self_mem_nhdsWithin] with y m h
    obtain ⟨p,b,rfl⟩ := h
    exact lt_of_not_ge fun g => m ⟨p,subset_closure ⟨b,g⟩,rfl⟩
  intro b hb
  let bad := {p : S→ℝ | Prob p ∧ b ≤ entropy p}
  have k : IsCompact bad := simplex.inter_right (isClosed_le continuous_const entropy_cont)
  have miss : x ∉ mean S '' bad := by
    rintro ⟨p,h,rfl⟩
    exact hb.not_ge (h.2.trans (below _ h.1))
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((k.image (mean S).continuous_of_finiteDimensional).isClosed.isOpen_compl.mem_nhds miss),
      self_mem_nhdsWithin] with y m h
  obtain ⟨p,a,e,g⟩ := attains S h
  exact lt_of_not_ge fun l => m ⟨p,⟨a,l.trans_eq g.symm⟩,e⟩

#print axioms continuous

end
end MatchingEntropy
