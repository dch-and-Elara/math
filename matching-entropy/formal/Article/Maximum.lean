import Article.Directions
import Article.Trace

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

open Filter
variable {v : V} {c : ℝ}

theorem W_restrict {s : Finset E} (k : ∀ e,e∉s → x e=0) (G : Net V E) (v) :
    ∑ e∈s \ G.star v,B (x e) = G.W v x := by
  apply sum_subset
  · exact fun _ he => mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩
  intro e he b
  rw [k e (fun g => b (mem_sdiff.mpr ⟨g,(mem_filter.mp he).2⟩)),b0]

theorem F_restrict {s : Finset E} (k : ∀ e,e∉s → x e=0) : ∑ e∈s,F (x e)=Fsum x :=
  sum_subset (subset_univ _) fun e _ b => by rw [k e b,f0]

theorem barrier (h : x∈hull G.states) (k : G.Slack x) (n : 6≤G.verts.card)
    (q : ∀ᶠ y in 𝓝 x, y∈hull G.states → G.gap v c y ≤ G.gap v c x) :
    ∑ e∈supp x,(x e-1) - (-(Module.finrank ℝ (G.Dir x):ℝ)) -
      c * ∑ e∈supp x \ G.star v, -x e ≤ 0 := by
  have a := necessary h
  obtain ⟨T,w,b⟩ := directions a k
  have l : (0:G.Dir x) ∈ interior (convexHull ℝ (Set.range T.u)) := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [b] with y hy using (T.hull_iff y).mpr hy
  have : Nonempty (G.face x) := by
    obtain ⟨p,r,_⟩ := b.self_of_nhds
    obtain ⟨j,_⟩ := r.exists
    exact ⟨j⟩
  obtain ⟨θ,m,t⟩ := T.h_trace l
  have f := Chart.Trace.add (T:=T) (θ:=θ) (s:=supp x)
    (f:=fun e y => F (T.lift y e)) (r:=fun e => x e-1)
    (fun e he => Chart.f_trace m ((supp_mem _).mp he))
  have d := Chart.Trace.add (T:=T) (θ:=θ) (s:=supp x \ G.star v)
    (f:=fun e y => B (T.lift y e)) (r:=fun e => -x e)
    (fun e _ => Chart.b_trace m (forced a k n e))
  apply (f.diff (c:=c) t d).test
  have u : Tendsto T.lift (𝓝 0) (𝓝 x) := by simpa only [T.zero] using (T.continuous.tendsto 0)
  have g (y) (hy : T.lift y∈hull (G.face x)) :
      T.lift y∈hull G.states ∧
      (∑ e∈supp x,F (T.lift y e)) - H (G.face x) (T.lift y) -
        c * (∑ e∈supp x \ G.star v,B (T.lift y e)) = G.gap v c (T.lift y) := by
    have h := (included (A:=G.face x) (S:=G.states) (filter_subset _ _) hy).1
    have p : ∀ e,0 < T.lift y e → e∈supp x :=
      fun e he => Classical.byContradiction fun z => he.ne' (w y e z)
    have r : H (G.face x) (T.lift y)=H G.states (T.lift y) := (restricted h p).2
    rw [F_restrict (w y),W_restrict (w y),r]
    exact ⟨h,rfl⟩
  filter_upwards [b,u.eventually q] with y hy yy
  exact ((g y hy).2.trans_le (yy (g y hy).1)).trans_eq
    ((g 0 b.self_of_nhds).2.trans (congrArg _ T.zero)).symm

theorem cannot_max (h : x∈hull G.states) (n : 6≤G.verts.card) (hv : v∈G.verts)
    (p : (G.verts.card:ℝ)/2 < c * (G.verts.card/2-1:ℝ))
    (q : ∀ᶠ y in 𝓝 x, y∈hull G.states → G.gap v c y ≤ G.gap v c x) :
    ¬ G.Slack x := by
  intro k
  have a := necessary h
  have z (e) (b : e∉supp x) : x e=0 := by simp at b;exact le_antisymm b (a.nn _)
  have r : ∑ e∈supp x,x e=(G.verts.card:ℝ)/2 := by
    rw [sum_subset (subset_univ _) (fun e _ b => z e b)]
    linarith [a.total]
  have m : ∑ e∈supp x \ G.star v,x e=(G.verts.card:ℝ)/2-1 := by
    have b := sum_sdiff (show supp x ∩ G.star v ⊆ supp x from inter_subset_left) (f:=x)
    have u : supp x \ (supp x ∩ G.star v)=supp x \ G.star v := by ext;simp
    rw [u,sum_subset (show supp x ∩ G.star v ⊆ G.star v from inter_subset_right)
      (fun e he g => z e (fun a => g (mem_inter.mpr ⟨a,he⟩))),a.degree _ hv,r] at b
    linarith
  have t := barrier h k n q
  rw [sum_sub_distrib,r,sum_const,nsmul_eq_mul,mul_one,sum_neg_distrib,m,G.dir_dim] at t
  have b : (supp x).card ≤ G.verts.card + Module.finrank ℝ (G.kernel x) :=
    (G.rank _).trans (Nat.add_le_add_right (card_le_card (filter_subset _ _)) _)
  have i : ((supp x).card:ℝ) ≤ G.verts.card + (Module.finrank ℝ (G.kernel x):ℝ) := by
    exact_mod_cast b
  unfold kernel at i
  linarith

end Net
end
end MatchingEntropy
