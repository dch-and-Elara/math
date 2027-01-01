import Article.Neighborhood
import Article.Obstruction
import Article.Glue

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

open Filter

theorem extreme_slack (a : x ∈ ({x | G.Poly x} : Set _).extremePoints ℝ) (k : G.Slack x) :
    x∈hull G.states := by
  have h : G.Poly x := a.1
  by_cases u : (frac x).Nonempty
  · have t : LinearMap.ker (G.incidence (frac x)) ≠ ⊥ :=
      fun z => h.noninj u (LinearMap.ker_eq_bot.mp z)
    obtain ⟨p,v,b⟩ := (Submodule.ne_bot_iff _).mp t
    let d := pad (frac x) p
    have m : d≠0 := fun r => b (pad_inj _ (r.trans (map_zero _).symm))
    let f (r : ℝ) := x + r • d
    have near : ∀ᶠ r in 𝓝 (0:ℝ),G.Poly (f r) := by
      apply feasible_of_slack h k (by unfold f;fun_prop) (by simp [f])
      · intro e i r
        have z : d e=0 := pad_local p (by simp [i])
        simp [f,i,z]
      intro r w hw
      simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,
        ←Finset.mul_sum,h.degree w hw,show ∑ e∈G.star w,d e=0 from G.balanced v hw,
        mul_zero,add_zero]
    have y : ∀ᶠ r in 𝓝 (0:ℝ),G.Poly (f (-r)) :=
      (show Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 0) by simpa using
        (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto).eventually near
    have q : ∀ᶠ r in 𝓝[>] (0:ℝ),0<r := self_mem_nhdsWithin
    obtain ⟨r,c,l,s⟩ := (q.and ((near.and y).filter_mono nhdsWithin_le_nhds)).exists
    have z : (1/2:ℝ) • f r + (1/2:ℝ) • f (-r)=x := by
      ext i;simp [f];ring
    have e : f r=x := a.2 l s ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,z⟩
    apply (m _).elim
    ext i
    have w := congrFun e i
    simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at w
    exact (mul_eq_zero.mp (show r*d i=0 by linarith)).resolve_left c.ne'
  have d : x = coord (supp x) := by
    ext i
    rcases (h.nn i).eq_or_lt with m|m
    · simp [coord,←m]
    have g : x i=1 := (h.one i).eq_or_lt.resolve_right (fun g =>
      u ⟨i,(frac_mem _).mpr ⟨m,g⟩⟩)
    simp [coord,g]
  rw [d] at h ⊢
  rw [member_iff]
  refine ⟨?_,?_⟩
  · intro e he
    by_contra w
    have k := h.dead e w
    simp only [coord,ite_eq_left he] at k
    norm_num at k
  intro v hv
  have w := h.degree v hv
  rw [inter_comm,←filter_mem_eq_inter]
  simp only [coord,←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_eq_one] at w
  exact w

/-- Edmonds' perfect matching polytope, allowing parallel labels. -/
theorem edmonds (h : G.Poly x) : x∈hull G.states := by
  induction hn : G.verts.card using Nat.strong_induction_on generalizing G x with
  | ind n ih =>
    have m : ({x | G.Poly x} : Set _).extremePoints ℝ ⊆ hull G.states := by
      intro y a
      by_cases k : G.Slack y
      · exact extreme_slack a k
      have b : G.Poly y := a.1
      unfold Slack at k;push Not at k
      obtain ⟨S,c,t⟩ := k
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card from by have := c.2.2.1;omega)
      obtain ⟨A,R,w,u,i,j,l,r,_⟩ := children b c (t.antisymm (b.odd S c.1 c.2.1)) hv
      exact (u.glue b (ih _ (by omega) l rfl) (ih _ (by omega) r rfl)).1
    have g : Convex ℝ (hull G.states) := by rw [hull_eq];apply convex_convexHull
    have e := closure_convexHull_extremePoints G.compact_poly G.convex_poly
    exact (closure_minimal (convexHull_min m g) (compact _).isClosed)
      (by rw [e];exact h)

theorem poly_iff : x∈hull G.states ↔ G.Poly x := ⟨necessary,edmonds⟩
#print axioms edmonds

end Net
end
end MatchingEntropy
