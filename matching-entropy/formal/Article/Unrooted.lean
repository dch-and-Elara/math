import Article.Optimum

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

theorem average (a : G.Poly x) :
    ∑ v∈G.verts,G.W v x=(G.verts.card-2:ℝ)*Bsum x := by
  have h := G.sum_stars G.verts univ (fun e => B (x e))
  simp only [univ_inter] at h
  have k : ∑ e,(G.ends G.verts e).card * B (x e) = 2*Bsum x := by
    rw [Bsum,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [G.active]
    split
    · norm_num
    next w => simp [a.dead _ w]
  simp only [W_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,h,k];ring

theorem unrooted {m : ℕ} (b : G.verts.card=2*m) (p : 0 < m) (h : x∈hull G.states)
    {c : ℝ} (a : Universal c) :
    Fsum x-c*(1-1/(m:ℝ))*Bsum x ≤ H G.states x := by
  have k := sum_le_sum (s:=G.verts) (fun v hv => a _ _ G v hv x h)
  rw [←Finset.mul_sum,average (necessary h),sum_const,nsmul_eq_mul,b,D,
    Nat.cast_mul,Nat.cast_ofNat] at k
  have u : 0<(m:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ u
  field_simp
  linarith

theorem fixed_order {m : ℕ} (b : G.verts.card=2*m) (p : 0 < m) (h : x∈hull G.states) :
    Fsum x-C₆*(1-1/(m:ℝ))*Bsum x ≤ H G.states x :=
  unrooted b p h universal

theorem zero_D {M} (a : G.Perfect M) : G.D (coord M)=0 := by
  obtain ⟨p,b,m,z⟩ := attains _ (member_iff.mpr a)
  let j : G.states := ⟨M,G.state.mpr a⟩
  have t (i : G.states) (u : p i≠0) : i=j := by
    apply Subtype.ext
    apply eq_of_subset_of_card_le _ (equal_size (G.valid j) (G.valid i)).le
    intro e he
    have d := nozero b u he
    rw [m,coord] at d
    change e∈M
    split at d
    · assumption
    linarith
  have q : p j=1 := by
    have k := b.total
    rwa [sum_eq_single_of_mem _ (mem_univ j) (fun i _ d =>
      Classical.byContradiction fun w => d (t i w))] at k
  have g : entropy p=0 := by
    change ∑ i,F (p i)=0
    apply sum_eq_zero; intro i _
    by_cases v : p i=0
    · simp [v]
    rw [t i v,q,f1]
  rw [D,←z,g,sub_zero,Fsum]
  exact sum_eq_zero fun e _ => by unfold coord;split <;> simp

theorem denominator (s : G.Simple) {v} (k : v∈G.verts) (h : x∈hull G.states) :
    G.W v x=0 ↔ ∃ M,G.Perfect M ∧ x=coord M := by
  constructor
  · intro w
    obtain ⟨A,b⟩ := near_one s h k
    obtain ⟨p,a,rfl⟩ := h
    have d := twice s a A
    have z : deficit p A=0 := by
      have g : 0 ≤ deficit p A := sub_nonneg.mpr (a.le_one _)
      linarith
    refine ⟨A.val,G.valid A,?_⟩
    ext e
    unfold coord
    have u := marginals (x:=mean G.states p) (S:=G.states) ⟨_,a,rfl⟩ e
    split
    next m => linarith [missing a e m]
    next m => linarith [new_small a e m]
  rintro ⟨M,_,rfl⟩
  exact sum_eq_zero fun e _ => by unfold coord;split <;> simp

#print axioms fixed_order

end Net
end
end MatchingEntropy
