import Article.Maximum
import Article.Small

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

theorem W_cont (G : Net V E) (v : V) : Continuous (G.W v) :=
  continuous_finsetSum _ fun i _ => Bcont.comp (continuous_apply i)

theorem F_cont : Continuous (Fsum (E:=E)) :=
  continuous_finsetSum _ fun i _ => Fcont.comp (continuous_apply i)

theorem D_cont (G : Net V E) : ContinuousOn G.D (hull G.states) :=
  F_cont.continuousOn.sub (MatchingEntropy.continuous _)

theorem gap_cont (G : Net V E) (v : V) (c : ℝ) :
    ContinuousOn (G.gap v c) (hull G.states) :=
  G.D_cont.sub (continuous_const.mul (G.W_cont v)).continuousOn

def Bound (G : Net V E) (v : V) (c : ℝ) :=
  ∀ y∈hull G.states,G.D y ≤ c*G.W v y

theorem cut_step (h : x∈hull G.states) (b : v∈G.verts) (a : ¬G.Slack x)
    (ih : ∀ (C : Net V E), C.verts.card<G.verts.card → ∀ w∈C.verts,C.Bound w c) :
    G.D x ≤ c*G.W v x := by
  have m := necessary h
  obtain ⟨S,u,t,l⟩ := split_exists m a b
  obtain ⟨A,R,w,s,i,j,f,g,k,e,d,r⟩ := children m u t l
  have p := edmonds f
  have q := edmonds g
  rw [←s.W_add m k e d r,mul_add]
  exact (s.D_sub m p q).trans (add_le_add (ih _ i _ k _ p) (ih _ j _ d _ q))

theorem split_six (h : x∈hull G.states) (b : v∈G.verts) (n : G.verts.card=6)
    (a : ¬G.Slack x) : G.D x ≤ κ₀ * G.W v x := by
  refine cut_step h b a ?_
  intro C i w k y hy
  have m := Nat.even_iff.mp (even_order (necessary hy))
  exact small (by omega) k hy

theorem extension (l : κ₀ ≤ c) (u : (full 6).Bound 0 c) (G : Net V E) (v : V)
    (b : v∈G.verts) : G.Bound v c := by
  have j := interval.1
  induction hn : G.verts.card using Nat.strong_induction_on generalizing G v with
  | ind n ih =>
    intro x h
    have r := Nat.even_iff.mp (even_order (necessary h))
    by_cases a : n≤4
    · exact (small (by omega) b h).trans (mul_le_mul_of_nonneg_right l (W_nn (necessary h) v))
    by_cases k : n=6
    · exact reduce (hn.trans k) b 0 (by linarith) u h
    have y : 8 ≤ G.verts.card := by omega
    have z : (8:ℝ) ≤ G.verts.card := by exact_mod_cast y
    have p : (G.verts.card:ℝ)/2 < c*(G.verts.card/2-1:ℝ) := by
      have d := mul_lt_mul_of_pos_right (j.trans_le l)
        (show (0:ℝ)<G.verts.card/2-1 by linarith)
      linarith
    obtain ⟨q,t,m⟩ := (compact _).exists_isMaxOn ⟨x,h⟩ (gap_cont G v c)
    have w := cannot_max t (by omega) b p
      (Eventually.of_forall (fun _ hy => m hy))
    have d : G.D q ≤ c*G.W v q := cut_step t b w (fun C i u j => ih _ (by omega) C u j rfl)
    exact sub_nonpos.mp ((m h).trans (sub_nonpos.mpr d))
#print axioms extension

end Net
end
end MatchingEntropy
