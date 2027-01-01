import Article.NearCaps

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
theorem dist_zero (a : Prob p) (A : G.states) (z : deficit p A=0) :
    dist A (mean G.states p)=0 := by
  apply sum_eq_zero
  intro e he
  exact le_antisymm ((new_small a e (mem_sdiff.mp he).2).trans_eq z)
    (marginals (S:=G.states) ⟨p,a,rfl⟩ e).1

theorem cap_conclude (s : G.Simple) (_k : v∈G.verts) (a : Prob p) (A : G.states)
    {r c : ℝ} (u : 0≤c)
    (b : dist A (mean G.states p)/2*(-Real.log (deficit p A)+1-deficit p A)
        ≤ G.W v (mean G.states p) ∧ G.D (mean G.states p) ≤
        G.W v (mean G.states p)+dist A (mean G.states p)*(r+deficit p A))
    (m : 0<deficit p A → r+deficit p A ≤
          c/2*(-Real.log (deficit p A)+1-deficit p A)) :
    G.D (mean G.states p) ≤ (1+c)*G.W v (mean G.states p) := by
  have n : 0≤deficit p A := sub_nonneg.mpr (a.le_one _)
  have d := twice s a A
  rcases n.eq_or_lt with t|t
  · rw [dist_zero a A t.symm] at b
    have w := W_nn (G:=G) (x:=mean G.states p) (necessary ⟨p,a,rfl⟩) v
    linarith [mul_nonneg u w,b.2]
  have f := mul_le_mul_of_nonneg_right b.1 u
  have j := mul_le_mul_of_nonneg_left (m t) (show 0 ≤ dist A (mean G.states p) by linarith)
  linarith [b.2]

theorem caps (s : G.Simple) (k : v∈G.verts) (h : x∈hull G.states)
    (n : G.verts.card=6) (A : G.states) :
    (dist A x ≤ 1/64 → G.D x ≤ 17/12*G.W v x) ∧
    (dist A x ≤ 1/1024 → G.D x ≤ 4/3*G.W v x) := by
  obtain ⟨p,a,rfl⟩ := h
  have b := cap_six s k a A n
  have r := twice s a A
  constructor
  · intro y
    rw [show (17:ℝ)/12=1+5/12 by norm_num]
    exact cap_conclude s k a A (by norm_num) b (fun t => by
      linarith [log128 t (by linarith)])
  intro y
  rw [show (4:ℝ)/3=1+1/3 by norm_num]
  exact cap_conclude s k a A (by norm_num) b (fun t => by
    linarith [log2048 t (by linarith)])

theorem tip (s : G.Simple) (k : v∈G.verts) (h : x∈hull G.states) (n : G.verts.card=6) :
    (G.W v x ≤ 1/128 → G.D x ≤ 17/12*G.W v x) ∧
    (G.W v x ≤ 1/2048 → G.D x ≤ 4/3*G.W v x) := by
  obtain ⟨A,b⟩ := near_one s h k
  exact ⟨fun y => (caps s k h n A).1 (by linarith),fun y => (caps s k h n A).2 (by linarith)⟩

/-- Uniform one-sided limit estimate at every simple matching vertex. -/
theorem cap_limit (s : G.Simple) (k : v∈G.verts) (A : G.states)
    {ε : ℝ} (u : 0<ε) :
    ∃ t : ℝ, 0<t ∧ ∀ x∈hull G.states,dist A x ≤ t →
      G.D x ≤ (1+ε)*G.W v x := by
  let l : ℝ := (outside A).card+1
  let b := 2*(Real.log l+1)/ε
  refine ⟨Real.exp (-b),Real.exp_pos _,?_⟩
  rintro _ ⟨p,a,rfl⟩ w
  have h : ((outside A).card:ℝ) ≤ 2*l := by unfold l;linarith [(Nat.cast_nonneg (α:=ℝ) (outside A).card)]
  have r := off_sum a A h (by unfold l;positivity) s
  have z := cap_ineq s k a A (r:=Real.log l) (by linarith [tail_nn a A])
  apply cap_conclude s k a A u.le z
  intro d
  have f := Real.log_le_log d (show deficit p A ≤ Real.exp (-b) from by linarith [twice s a A])
  rw [Real.log_exp] at f
  have q : deficit p A ≤ 1 := sub_le_self _ (a.nonneg _)
  have p0 : b≤-Real.log (deficit p A)+1-deficit p A := by linarith
  have m := mul_le_mul_of_nonneg_left p0 u.le
  have i : ε*b=2*(Real.log l+1) := by unfold b;field_simp
  linarith

end Net
end
end MatchingEntropy
