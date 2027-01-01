import Article.Face
import Article.Potts

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

variable {v : V} {A : G.states} {p : G.states →ℝ}

theorem fixed_sum (s : G.Simple) (b : G.verts.card=6) (a : Prob p)
    {e} (h : mean G.states p e=1) {f : ℝ→ℝ} (z : f 0=0) (w : f 1=0) :
    ∑ i,f (mean G.states p i) = 2*∑ j,f (p j) := by
  let q := fun i => f (p i)
  have u : mean G.states q e=∑ j,q j := by
    rw [line]
    apply sum_subset (filter_subset _ _)
    intro i hi l
    have r : p i=0 := Classical.byContradiction fun k => l (mem_filter.mpr ⟨hi,sure a h k⟩)
    simp [q,r,z]
  have r : ∑ i,mean G.states q i=3*∑ j,q j := by
    have t (j : G.states) : j.val.card=3 := by have := G.size (G.valid j);omega
    rw [mean_sum]
    simp only [inter_univ,t,Nat.cast_ofNat,←sum_mul,mul_comm]
  have m : ∑ i∈univ.erase e,f (mean G.states p i) =
      ∑ i∈univ.erase e,mean G.states q i :=
    sum_congr rfl fun i hi => fixed_read s b a h (mem_erase.mp hi).1.symm z
  rw [←sum_erase_add _ _ (mem_univ e),h,w,add_zero,m]
  rw [←sum_erase_add _ _ (mem_univ e),u] at r
  change _=2*∑ j,q j
  linarith

theorem face_values (s : G.Simple) (b : G.verts.card=6) (a : Prob p)
    {e} (h : mean G.states p e=1) (k : v∈G.verts) (r : e∉G.star v) :
    G.D (mean G.states p)=entropy p ∧ G.W v (mean G.states p)=∑ i,B (p i) := by
  have d : Fsum (mean G.states p)=2*entropy p := fixed_sum s b a h f0 f1
  have u : ∑ i∈G.star v,B (mean G.states p i)=∑ i,B (p i) := by
    have j : ∑ i∈G.star v,B (mean G.states p i)=
        ∑ i∈G.star v,mean G.states (fun j => B (p j)) i :=
      sum_congr rfl fun i hi => fixed_read s b a h (by rintro rfl;exact r hi) b0
    rw [j,mean_sum];simp only [fun i => (G.valid i).2 _ k,Nat.cast_one,mul_one]
  rw [D,d,fixed_max s b a h,W_sub,u,Bsum,fixed_sum s b a h b0 b1]
  constructor <;> ring

theorem push_entries {J : Type} [Fintype J] (p : J→ℝ) {r : J→E}
    (k : Function.Injective r) {f : ℝ→ℝ} (z : f 0=0) :
    ∑ e,f (push p r e)=∑ i,f (p i) := by
  rw [←sum_fiberwise univ r (fun i => f (p i))]
  refine sum_congr rfl fun i _ => ?_
  by_cases b : ∃ j,r j=i
  · obtain ⟨j,rfl⟩ := b
    simp [push,k.eq_iff,sum_filter]
  push Not at b
  simp [push,b,z]

end Net
end
end MatchingEntropy
