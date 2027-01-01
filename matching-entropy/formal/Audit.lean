import Article
open MFS.OddWheelLabelled MFS.OddWheelRooted MFS.OddWheelCurvature
example {r : ℕ} (hr : 1 ≤ r) {L : Edge r → Type*} [∀ e, Fintype (L e)] (P : LabelLaw L) :
    ∃ H, IsGreatest {h : ℝ | ∃ Q : LabelLaw L, sameLabelMarginals P Q ∧ labelEntropy Q=h} H ∧
      (∀ v : Node r, labelF P-H ≤ K0*labelW P v) := original_L34_all_parallel_extensions hr P
#print axioms original_L34_all_parallel_extensions
#print axioms MFS.OddWheelWorstRoot.Coordinates.true_fibre_maximum_entropy
#print axioms MFS.OddWheelIndexedLaw.hub_root_is_worst
#print axioms MFS.OddWheelRooted.three_uniform_sharp

namespace MatchingEntropy.Net
open scoped Classical
open Finset
variable {V E : Type} [Fintype E] {G : Net V E} {x : E→ℝ}

example : x∈hull G.states ↔ G.Poly x := poly_iff
example (v : V) (hv : v∈G.verts) (h : x∈hull G.states) :
    Fsum x - H G.states x ≤ (4607/3072) * ∑ e with e∉G.star v, B (x e) :=
  explicit_bound G v hv x h
example : (∃ y∈hull (full 6).states,0 < (full 6).W 0 y ∧
      (full 6).D y / (full 6).W 0 y=C₆) ∧
    (4/3<Real.log 3/(2*Real.log (3/2)) ∧ Real.log 3/(2*Real.log (3/2))≤C₆ ∧ C₆≤4607/3072) ∧
    IsLeast {c : ℝ | ∀ (A I : Type) [Fintype I] (N : Net A I) v,v∈N.verts →
      ∀ y∈hull N.states,Fsum y - H N.states y ≤ c * N.W v y} C₆ := six_vertex
example {m : ℕ} (n : G.verts.card=2*m) (a : 0 < m) (h : x∈hull G.states) :
    Fsum x-C₆*(1-1/(m:ℝ))*Bsum x ≤ H G.states x := fixed_order n a h
#print axioms edmonds
#print axioms Split.exact_D
#print axioms Map.exact_loss
#print axioms explicit_bound
#print axioms six_vertex
#print axioms fixed_order
#print axioms denominator
#print axioms cap_limit
end MatchingEntropy.Net

namespace MatchingEntropy.Net
open scoped Classical
variable {V E : Type} [Fintype E] {G : Net V E} {x : E → ℝ}
example (s : G.Simple) {v} (hv : v∈G.verts) (h : x∈hull G.states)
    (a : ¬∃ M,G.Perfect M ∧ x=coord M) :
    Fsum x - H G.states x < 3/2 * G.W v x := strict_at_nonvertex s hv h a
example {m : ℕ} (n : G.verts.card=2*m) (p : 0 < m) (h : x∈hull G.states) :
    Fsum x - (3/2-1/3072)*(1-1/(m:ℝ))*Bsum x ≤ H G.states x := explicit_average n p h
#print axioms strict_at_nonvertex
#print axioms explicit_average
end MatchingEntropy.Net

namespace MatchingEntropy.Net
open Filter Topology
example {V E : Type} [Fintype E] {G : Net V E} (s : G.Simple) {v} (hv : v∈G.verts) (A : G.states) :
    limsup (fun y => (Fsum y-H G.states y)/G.W v y)
      (𝓝[hull G.states \ {coord A.val}] (coord A.val)) ≤ 1 := ratio_limsup s hv A
#print axioms ratio_limsup
end MatchingEntropy.Net

namespace MatchingEntropy.Net
example (y : Edge 6 → ℝ) (a : y∈hull Six.states) (b : ∀ A : Six.states,1/64 ≤ dist A y) (v : Fin 6) :
    1/128 ≤ Six.W v y ∧ Six.W v y ≤ 2 ∧
    1/1536 ≤ 3/2*Six.W v y-Six.D y ∧
    1/3072 ≤ (3/2*Six.W v y-Six.D y)/Six.W v y := truncated_bounds ⟨a,b⟩ v
#print axioms uniform_truncated
#print axioms truncated_bounds
end MatchingEntropy.Net
