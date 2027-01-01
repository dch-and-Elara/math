import Article.Clip
import Article.Fraction

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
open Filter Set
variable {G : Net V E} [Fintype E] {x : E→ℝ}

theorem feasible_of_slack (h : G.Poly x) (k : G.Slack x)
    {Y : Type} [TopologicalSpace Y] {a : Y} {f : Y → E→ℝ} (c : Continuous f)
    (z : f a=x) (fix : ∀ e,x e=0 → ∀ b,f b e=0)
    (stars : ∀ b,∀ v∈G.verts,∑ e∈G.star v,f b e=1) :
    ∀ᶠ b in 𝓝 a,G.Poly (f b) := by
  have nn : ∀ᶠ b in 𝓝 a,∀ e,0≤f b e := by
    apply eventually_all.mpr
    intro e
    rcases (h.nn e).eq_or_lt with p|p
    · exact Eventually.of_forall (fun b => (fix e p.symm b).ge)
    have g : Continuous (fun b => f b e) := by fun_prop
    rw [←z] at p
    filter_upwards [g.continuousAt.eventually (Ioi_mem_nhds p)] with b hb
    exact (show 0<f b e from hb).le
  have m : ∀ᶠ b in 𝓝 a,∀ T : G.verts.powerset, G.Proper T.val →
      1 < ∑ e∈G.cut T.val,f b e := by
    apply eventually_all.mpr
    intro T
    by_cases u : G.Proper T.val
    · have p := k T.val u
      rw [←z] at p
      have g : Continuous (fun b => ∑ e∈G.cut T.val,f b e) := by fun_prop
      filter_upwards [g.continuousAt.eventually (Ioi_mem_nhds p)] with b hb _
      exact hb
    exact Eventually.of_forall fun _ d => (u d).elim
  filter_upwards [nn,m] with b v w
  refine ⟨v,fun e he => fix _ (h.dead e he) _,stars b,?_⟩
  intro S hs o
  by_cases one : S.card=1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp one
    rw [cut_one,stars _ _ (hs (mem_singleton_self _))]
  by_cases two : (G.verts \ S).card=1
  · obtain ⟨i,g⟩ := card_eq_one.mp two
    have r : i∈G.verts := sdiff_subset (show i∈G.verts \ S by simp [g])
    rw [←G.complement hs,g,cut_one,stars _ _ r]
  have f := Nat.odd_iff.mp o
  have t := Nat.odd_iff.mp (odd_of_compl hs o (even_order h))
  exact (w ⟨S,mem_powerset.mpr hs⟩ ⟨hs,o,by dsimp;omega,by dsimp;omega⟩).le

theorem convex_poly (G : Net V E) : Convex ℝ {x | G.Poly x} := by
  intro x a y b u v hu hv w
  change G.Poly x at a; change G.Poly y at b
  refine ⟨fun e => add_nonneg (mul_nonneg hu (a.nn e)) (mul_nonneg hv (b.nn e)),
    fun e he => by simp [a.dead e he,b.dead e he],?_,?_⟩
  · intro i hi
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←Finset.mul_sum,
      a.degree i hi,b.degree i hi,mul_one,w]
  intro S h o
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←Finset.mul_sum]
  exact w.ge.trans (add_le_add (le_mul_of_one_le_right hu (a.odd S h o))
    (le_mul_of_one_le_right hv (b.odd S h o)))

theorem compact_poly (G : Net V E) : IsCompact {x | G.Poly x} := by
  refine (isCompact_Icc (a:=fun _ : E => (0:ℝ)) (b:=fun _ => (1:ℝ))).of_isClosed_subset
    ?_ (fun x h => ⟨h.nn,h.one⟩)
  unfold Poly
  simp only [Set.ofPred_and,Set.ofPred_forall]
  repeat' first | apply IsClosed.inter | (apply isClosed_iInter;intro) | (apply isClosed_eq <;> fun_prop) | (apply isClosed_le <;> fun_prop)
end Net

end
end MatchingEntropy
