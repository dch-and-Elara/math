import Article.Reduction
import Article.Caps

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

variable {v : V} {A : G.states} {p : G.states →ℝ}

open Filter

theorem big_gap (s : G.Simple) (k : v∈G.verts) (h : x∈hull G.states)
    (n : G.verts.card=6) (b : 1/128 ≤ G.W v x) {c : ℝ} (d : 3/2<c) :
    G.gap v c x ≤ -(1/1536) := by
  let Q := hull G.states ∩ {y | 1/128 ≤ G.W v y}
  have m : IsCompact Q := (compact _).inter_right (isClosed_le continuous_const (G.W_cont _))
  obtain ⟨y,a,u⟩ := m.exists_isMaxOn ⟨x,h,b⟩ ((G.gap_cont v c).mono Set.inter_subset_left)
  have w : 1/128 ≤ G.W v y := a.2
  have r : G.D y ≤ 17/12 * G.W v y := by
    rcases w.eq_or_lt with j|j
    · exact (tip s k a.1 n).1 j.ge
    have z : ∀ᶠ q in 𝓝 y,q∈hull G.states → G.gap v c q ≤ G.gap v c y := by
      filter_upwards [(G.W_cont v).continuousAt.eventually (Ioi_mem_nhds j)] with q g l
      exact u ⟨l,(show 1/128<G.W v q from g).le⟩
    have p : (G.verts.card:ℝ)/2 < c*(G.verts.card/2-1:ℝ) := by rw [n];norm_num;linarith
    have e := cannot_max a.1 n.ge k p z
    exact (split_six a.1 k n e).trans (mul_le_mul_of_nonneg_right
      (by linarith [interval.2]) (by linarith))
  have g := mul_le_mul_of_nonneg_right d.le (show 0≤G.W v y by linarith)
  apply (u (show x∈Q from ⟨h,b⟩)).trans
  unfold gap;linarith

theorem absolute (s : G.Simple) (k : v∈G.verts) (h : x∈hull G.states)
    (n : G.verts.card=6) (b : 1/128 ≤ G.W v x) :
    G.D x - 3/2*G.W v x ≤ -(1/1536) := by
  have g : Continuous fun c : ℝ => G.gap v c x := by unfold gap;fun_prop
  have l := g.continuousWithinAt (x:=3/2) (s:=Set.Ioi (3/2))
  exact le_of_tendsto l (show ∀ᶠ c in 𝓝[>] (3/2:ℝ),G.gap v c x ≤ -(1/1536) from
    (show ∀ᶠ c in 𝓝[>] (3/2:ℝ),3/2<c from self_mem_nhdsWithin).mono
      fun _ hc => big_gap s k h n b hc)

theorem six_bound (s : G.Simple) (k : v∈G.verts) (n : G.verts.card=6) :
    G.Bound v (4607/3072) := by
  intro x h
  rcases le_total (G.W v x) (1/128) with a|a
  · exact ((tip s k h n).1 a).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (W_nn (necessary h) v))
  have u := W_max (necessary h) k
  rw [n] at u
  norm_num at u
  linarith [absolute s k h n a]

theorem explicit_bound (G : Net V E) (v : V) (h : v∈G.verts) :
    G.Bound v (4607/3072) :=
  extension (by linarith [interval.2]) (six_bound (full_simple _) (by simp) (by simp)) G v h

#print axioms explicit_bound

end Net
end
end MatchingEntropy
