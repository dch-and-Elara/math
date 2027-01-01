import Article.Taylor

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {X Y : Vel I} {j l : I}

open Filter

def rates (q : ℕ) (o : I) := {γ : ℝ | 0<γ ∧
    ∃ C : ℝ,0<C ∧ ∀ H,Torus o H → distance q o H ≤ C*residual q H ^ γ}

theorem no_faster (a : 2≤q) (n : Fintype.card I=2*q) (s : Seed q 2 o K)
    (b : X∉cone q o K) (u : Flat o X) (j : ℕ) (p : j≤1) (k : j=1 → linear q K X=0)
    {γ} (r : γ∈rates q o) : ((j:ℝ)+1)*γ ≤ 1 := by
  by_contra! g
  obtain ⟨h,C,c,t⟩ := r
  obtain ⟨D,d,y⟩ := upper s.exact X j p k
  obtain ⟨B,v,f⟩ := lower a n s b
  let e := ((j:ℝ)+1)*γ-1
  have ep : 0<e := sub_pos.mpr g
  have m : Tendsto (fun w : ℝ => C*D^γ*w^e) (𝓝[>] 0) (𝓝 0) := by
    have z := (Real.continuousAt_rpow_const 0 e (Or.inr ep.le)).tendsto
    have w := (z.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))).const_mul (C*D^γ)
    simpa [Real.zero_rpow ep.ne'] using w
  apply v.not_ge
  apply ge_of_tendsto m
  filter_upwards [f,y,self_mem_nhdsWithin] with w l i w0
  change 0<w at w0
  have z := (l.trans (t _ (s.torus.curve u w))).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (nonneg _ _) i h.le) c.le)
  rw [Real.mul_rpow d.le (by positivity),←Real.rpow_natCast_mul w0.le,Nat.cast_add,
    Nat.cast_one] at z
  rw [show e=((j:ℝ)+1)*γ-1 from rfl,Real.rpow_sub w0,Real.rpow_one,←mul_div_assoc,
    le_div_iff₀ w0,mul_assoc]
  exact z

theorem half (a : 2≤q) (n : Fintype.card I=2*q) (t : (locus q o).Nonempty) :
    (1/2:ℝ)∈rates q o := by
  have y : 0<hq q := by linarith [hq_ge a]
  refine ⟨by norm_num,Real.sqrt (4000000000*hq q),by positivity,fun H h => ?_⟩
  have g := harmonic_global a n h t
  rw [←Real.sqrt_eq_rpow,←Real.sqrt_mul (by positivity)]
  exact (Real.le_sqrt (distance_nn _ _ _) (mul_nonneg (by positivity) (nonneg q H))).mpr g

theorem whole (a : 2≤q) (n : Fintype.card I=2*q) (t : (locus q o).Nonempty)
    (p : AllPass q o) : (1:ℝ)∈rates q o := by
  obtain ⟨C,c,r⟩ := global_linear a n p t
  exact ⟨one_pos,C,c,fun H h => by rw [Real.rpow_one];exact r H h⟩

theorem sharp (a : 2≤q) (n : Fintype.card I=2*q) (t : (locus q o).Nonempty) :
    (AllPass q o → IsGreatest (rates q o) 1) ∧
    (¬AllPass q o → IsGreatest (rates q o) (1/2)) := by
  constructor
  · intro k
    refine ⟨whole a n t k,?_⟩
    intro γ r
    have h : ∃ K,Seed q 2 o K := by
      obtain ⟨H,w⟩ := t
      rcases (classification a n).mp w with u|⟨K,_,_,u,_⟩
      · exact ⟨_,u⟩
      exact ⟨_,u⟩
    obtain ⟨K,s⟩ := h
    obtain ⟨X,b,w⟩ := test_vector q o K a n
    simpa using no_faster a n s w b 0 (by decide) (by simp) r
  intro k
  refine ⟨half a n t,?_⟩
  intro γ r
  unfold AllPass at k;push Not at k
  obtain ⟨K,s,m⟩ := k
  obtain ⟨X,d,u⟩ := failure_vector s (by omega) n m
  have z := no_faster a n s u d.1 1 le_rfl (fun _ => d.2) r
  norm_num at z;linarith
#print axioms sharp

end
end PhasePowers
