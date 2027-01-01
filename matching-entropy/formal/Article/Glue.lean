import Article.Compatible

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

namespace Split
variable {A R : Net V E} {I : Finset E}

theorem glue (s : G.Split A R I) (h : G.Poly x)
    (l : mask A.live x∈hull A.states) (r : mask R.live x∈hull R.states) :
    x∈hull G.states ∧ H A.states (mask A.live x) + H R.states (mask R.live x)
      - entropy (mask I x) ≤ H G.states x := by
  obtain ⟨p,a,y,b⟩ := attains _ l
  obtain ⟨q,c,z,d⟩ := attains _ r
  have k : Common p q (tag s.root) (tag s.other) (mask I x) :=
    ⟨a,c,tag_law _ y,tag_law _ z⟩
  rw [←b,←d,←k.info]
  refine realize k.ok (fun t => t.1.val∪t.2.val)
    (fun t ht => s.union_valid _ _ (Common.supp ht).1)
    (fun i j hi hj => s.union_inj _ _ _ _ (Common.supp hi).1 (Common.supp hj).1) ?_
  intro e
  by_cases w : e∈G.live
  · rw [←s.join,mem_union] at w
    rcases w with i|i
    · refine (weighted (b:=fun t => coord t.1.val e) (fun t ht =>
        s.entry _ _ (Common.supp ht).1 i)).trans ?_
      rw [k.first (fun u => coord u.val e),←point,y,mask,ite_eq_left i]
    refine (weighted (b:=fun t => coord t.2.val e) (fun t ht => ?_)).trans ?_
    · rw [union_comm]
      exact s.swap.entry _ _ (Common.supp ht).1.symm i
    rw [k.second (fun u => coord u.val e),←point,z,mask,ite_eq_left i]
  rw [h.dead _ w]
  apply sum_eq_zero
  intro t _
  by_cases m : joint p q (tag s.root) (tag s.other) (mask I x) t=0
  · rw [m,zero_mul]
  have u := G.state.mp (s.union_valid t.1 t.2 (Common.supp m).1)
  simp [coord,show e∉t.1.val∪t.2.val from fun j => w (u.1 j)]
end Split

def Fsum (x : E→ℝ) := ∑ e,F (x e)
def Bsum (x : E→ℝ) := ∑ e,B (x e)
def W (G : Net V E) (v : V) (x : E→ℝ) := ∑ e with e∉G.star v,B (x e)
def D (G : Net V E) (x : E→ℝ) := Fsum x - H G.states x
def gap (G : Net V E) (v : V) (c : ℝ) (x : E→ℝ) := G.D x - c * G.W v x

theorem W_nn (h : G.Poly x) (v) : 0 ≤ G.W v x :=
  sum_nonneg fun e _ => Bpos (h.nn e) (h.one e)

theorem W_sub (G : Net V E) (v) (x : E→ℝ) :
    G.W v x = Bsum x - ∑ e∈G.star v,B (x e) := by
  have a := sum_filter_add_sum_filter_not (s:=univ) (fun e => e∈G.star v) (fun e => B (x e))
  rw [filter_mem_eq_inter,univ_inter] at a
  exact eq_sub_of_add_eq' a

namespace Split
variable {A R : Net V E} {I : Finset E}

theorem add (s : G.Split A R I) (h : G.Poly x) {f : ℝ→ℝ} (u : f 0 = 0) :
    ∑ e,f (mask A.live x e) + ∑ e,f (mask R.live x e) =
    ∑ e,f (x e) + ∑ e,f (mask I x e) := by
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have q : e∉A.live → e∉R.live → x e = 0 := by
    intro i j;apply h.dead;rw [←s.join];simp [i,j]
  rw [←s.meet]
  by_cases i : e∈A.live <;> by_cases j : e∈R.live <;>
    simp [mask,i,j,u,add_comm]; simp [q i j,u]

theorem W_add (s : G.Split A R I) (h : G.Poly x)
    {v w} (hv : v∈A.verts) (a : G.star v=A.star v) (hw : w∈R.verts) (b : R.star w=I) :
    A.W v (mask A.live x)+R.W w (mask R.live x)=G.W v x := by
  have t : (∑ e,B (mask I x e)) = ∑ e∈I,B (x e) := by
    simp [mask,apply_ite B]
  have d {T : Finset E} {U : Finset E} (r : T⊆U) :
      ∑ e∈T,B (mask U x e) = ∑ e∈T,B (x e) :=
    sum_congr rfl fun e he => by rw [mask,ite_eq_left (r he)]
  rw [W_sub,W_sub,W_sub,d (A.star_sub hv),d (R.star_sub hw),a,b]
  have k := s.add h b0
  rw [t] at k
  unfold Bsum;linarith

theorem D_sub (s : G.Split A R I) (h : G.Poly x)
    (l : mask A.live x∈hull A.states) (r : mask R.live x∈hull R.states) :
    G.D x ≤ A.D (mask A.live x)+R.D (mask R.live x) := by
  have k := (s.glue h l r).2
  change _ + _ - Fsum (mask I x) ≤ _ at k
  have a : Fsum (mask A.live x) + Fsum (mask R.live x) =
      Fsum x + Fsum (mask I x) := s.add h f0
  unfold D;linarith
end Split

end Net
end
end MatchingEntropy
