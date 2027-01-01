import Article.Main

namespace MatchingEntropy.Net
open scoped Classical
open Finset
variable {V E : Type} [Fintype E] {G : Net V E} {x : E → ℝ}

theorem strict_at_nonvertex (s : G.Simple) {v} (hv : v∈G.verts) (h : x∈hull G.states)
    (a : ¬∃ M,G.Perfect M ∧ x=coord M) : G.D x < 3/2 * G.W v x := by
  have pos : 0 < G.W v x := (W_nn (necessary h) v).lt_of_ne
    (Ne.symm fun he => a ((denominator s hv h).mp he))
  exact (explicit_bound G v hv x h).trans_lt (mul_lt_mul_of_pos_right (by norm_num) pos)

theorem explicit_average {m : ℕ} (n : G.verts.card=2*m) (p : 0 < m) (h : x∈hull G.states) :
    Fsum x - (3/2-1/3072)*(1-1/(m:ℝ))*Bsum x ≤ H G.states x := by
  rw [show (3:ℝ)/2-1/3072=4607/3072 by norm_num]
  exact unrooted n p h (fun _ _ _ N v hv => explicit_bound N v hv)

open Filter Topology

theorem near_vertex (s : G.Simple) {v} (hv : v∈G.verts) (A : G.states)
    {ε : ℝ} (e : 0<ε) :
    ∀ᶠ y in 𝓝[hull G.states \ {coord A.val}] (coord A.val), G.D y/G.W v y ≤ 1+ε := by
  obtain ⟨t,ht,c⟩ := cap_limit s hv A e
  have z : dist A (coord A.val)=0 := by
    apply sum_eq_zero
    exact fun i hi => ite_eq_right (mem_sdiff.mp hi).2
  have u : Continuous (dist A) := by unfold dist; fun_prop
  have m : ∀ᶠ y in 𝓝 (coord A.val), dist A y < t :=
    u.continuousAt.eventually (gt_mem_nhds (by rwa [z] : dist A (coord A.val) < t))
  filter_upwards [m.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy h
  have w := W_nn (necessary h.1) v
  rcases w.eq_or_lt with l|l
  · rw [←l,div_zero]; linarith
  exact (div_le_iff₀ l).mpr (c y h.1 hy.le)

theorem ratio_limsup (s : G.Simple) {v} (hv : v∈G.verts) (A : G.states) :
    limsup (fun y => G.D y/G.W v y) (𝓝[hull G.states \ {coord A.val}] (coord A.val)) ≤ 1 := by
  let F := 𝓝[hull G.states \ {coord A.val}] (coord A.val)
  let U := {a : ℝ | ∀ᶠ y in F, G.D y/G.W v y ≤ a}
  rw [limsup_eq]
  change sInf U ≤ 1
  by_cases b : BddBelow U
  · apply le_of_forall_pos_le_add
    exact fun ε hε => csInf_le b (show 1+ε ∈ U from near_vertex s hv A hε)
  rw [Real.sInf_of_not_bddBelow b]
  norm_num

noncomputable section
def truncated : Set (Edge 6 → ℝ) :=
  hull Six.states ∩ {x | ∀ A : Six.states, 1/64 ≤ dist A x}

theorem compact_truncated : IsCompact truncated := by
  apply (compact Six.states).inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun A => isClosed_le continuous_const
    (show Continuous (dist A) by unfold dist; fun_prop)

theorem uniform_truncated :
    mean Six.states (fun _ => 1/(Fintype.card Six.states : ℝ)) ∈ truncated := by
  have n := Fintype.card_le_of_injective three three_inj
  rw [Fintype.card_fin] at n
  have k : (3:ℝ) ≤ Fintype.card Six.states := by exact_mod_cast n
  let p := fun _ : Six.states => 1/(Fintype.card Six.states:ℝ)
  have a : Prob p := by
    refine ⟨fun i => by unfold p;positivity,?_⟩
    have b : (Fintype.card Six.states : ℝ) ≠ 0 := by linarith
    rw [sum_const,card_univ,nsmul_eq_mul]
    field_simp
  refine ⟨⟨p,a,rfl⟩,?_⟩
  intro A
  refine le_trans ?_ (twice (full_simple _) a A)
  have y : p A ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) k
  unfold deficit
  linarith

theorem truncated_bounds {y : Edge 6 → ℝ} (h : y∈truncated) (v : Fin 6) :
    1/128 ≤ Six.W v y ∧ Six.W v y ≤ 2 ∧
    1/1536 ≤ 3/2*Six.W v y-Six.D y ∧
    1/3072 ≤ (3/2*Six.W v y-Six.D y)/Six.W v y := by
  have hv : v∈Six.verts := by simp
  have n : Six.verts.card = 6 := by simp
  obtain ⟨A,a⟩ := near_one (full_simple _) h.1 hv
  have l : 1/128 ≤ Six.W v y := by linarith [h.2 A]
  have u : Six.W v y ≤ 2 := by
    have b := W_max (necessary h.1) hv
    rw [n] at b
    norm_num at b
    exact b
  have g := absolute (full_simple _) hv h.1 n l
  refine ⟨l,u,by linarith,(le_div_iff₀ (by linarith : 0 < Six.W v y)).mpr ?_⟩
  linarith
end

#print axioms compact_truncated
#print axioms uniform_truncated
#print axioms truncated_bounds
#print axioms near_vertex
#print axioms ratio_limsup
#print axioms strict_at_nonvertex
#print axioms explicit_average
end MatchingEntropy.Net
