import Article.Lower

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {X Y : Vel I} {j l : I}

open Filter

theorem taylor_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ→E} {n : ℕ} (h : ContDiff ℝ (n+1 : ℕ) f)
    (k : ∀ t,taylorWithinEval f n Set.univ 0 t=0) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),‖f t‖≤C*t^(n+1) := by
  let v := iteratedDerivWithin (n+1) f Set.univ 0
  let d := ((n+1:ℝ)*(n.factorial:ℝ))⁻¹
  have a := (taylor_isLittleO_univ (x₀:=0) h).def (show 0<(1:ℝ) from one_pos)
  refine ⟨1+‖d‖*‖v‖,by positivity,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds a,self_mem_nhdsWithin] with t y w
  change 0<t at w
  change ‖f t-taylorWithinEval f (n+1) Set.univ 0 t‖ ≤ 1*‖(t-0)^(n+1)‖ at y
  rw [taylorWithinEval_succ,k,zero_add,sub_zero,one_mul] at y
  have g := (norm_sub_norm_le (f t) ((d*t^(n+1)) • v)).trans y
  rw [norm_smul,norm_mul,Real.norm_eq_abs (t^(n+1)),abs_of_pos (by positivity)] at g
  linarith

theorem upper (s : Solution q o K) (X : Vel I) (m : ℕ) (u : m≤1)
    (w : m=1 → linear q K X=0) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),residual q (curve K X t) ≤ C*t^(m+1) := by
  let f := fun r : ℝ => field q K (r • X)
  have k : f 0=0 := by
    simp only [f,zero_smul,field,step_zero,error_zero.mpr s.2,error_zero.mpr s.flip.2]
    rfl
  have c : ContDiff ℝ 2 f := (smooth q K).comp (by fun_prop : ContDiff ℝ 2 (fun r : ℝ => r • X))
  have a : ContDiff ℝ (m+1:ℕ) f := c.of_le (by exact_mod_cast (show m+1≤2 by omega))
  apply taylor_bound a
  intro t
  rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
  · simpa using k
  have b : HasDerivAt (fun r : ℝ => r • X) X 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const X
  have h : HasFDerivAt (field q K) (linear q K) ((0:ℝ) • X) := by
    rw [zero_smul];exact (strict q K).hasFDerivAt
  have r : HasDerivAt f (linear q K X) 0 :=
    h.comp_hasDerivAt (l:=field q K) (l':=linear q K) (f:=fun t : ℝ => t • X) 0 b
  rw [w rfl] at r
  simp [iteratedDerivWithin_univ,k,r.deriv]

end
end PhasePowers
