import Article.Separation
import Article.Potts

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

variable {v : V}

omit [Fintype E] in
theorem Simple.states_le (s : G.Simple) (a : G.verts.card≤4) (b : v∈G.verts) :
    Fintype.card G.states ≤ 3 := by
  let z : Root G (G.star v) := ⟨v,b,rfl⟩
  have u (m : G.states) : tag z m∈m.val ∧ tag z m∈G.star v :=
    mem_inter.mp (by rw [tag_eq z];simp)
  have k : Function.Injective (tag z) := by
    intro m n i
    exact Subtype.ext (s.unique a (G.valid m) (G.valid n) (u m).1 (i.symm ▸ (u n).1))
  have d := card_le_card_of_injOn (tag z) (s:=univ) (t:=G.star v)
    (fun m _ => (u m).2) k.injOn
  rw [card_univ] at d
  have := s.degree b
  omega

omit [Fintype E] in
theorem Simple.read (s : G.Simple) (a : G.verts.card≤4) (p : G.states→ℝ)
    {f : ℝ→ℝ} (z : f 0=0) (e : E) :
    f (mean G.states p e)=mean G.states (fun i => f (p i)) e := by
  rw [line,line]
  by_cases b : ∃ m : G.states,e∈m.val
  · obtain ⟨m,h⟩ := b
    have t : univ.filter (fun j : G.states => e∈j.val)={m} := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun g => Subtype.ext (s.unique a (G.valid _) (G.valid _) g h),by rintro rfl;exact h⟩
    rw [t,sum_singleton,sum_singleton]
  push Not at b
  simp [b,z]

theorem Simple.low (s : G.Simple) (a : G.verts.card≤4) (b : v∈G.verts)
    (h : x∈hull G.states) : G.D x ≤ κ₀ * G.W v x := by
  obtain ⟨p,w,rfl,g⟩ := attains _ h
  let m : ℝ := G.verts.card/2
  have u (j : G.states) : (j.val.card:ℝ)=m := by
    have k : (G.verts.card:ℝ) = 2*j.val.card := by exact_mod_cast G.size (G.valid j)
    unfold m;linarith
  have z {f : ℝ→ℝ} (e : f 0=0) : ∑ i,f (mean G.states p i) = m * ∑ j,f (p j) := by
    simp only [s.read a p e,mean_sum,inter_univ,u,←Finset.sum_mul,mul_comm m]
  have r : ∑ i∈G.star v,B (mean G.states p i) = ∑ j,B (p j) := by
    simp only [s.read a p b0,mean_sum,fun j => (G.valid j).2 v b,Nat.cast_one,mul_one]
  have y : 1 ≤ m := by
    obtain ⟨j,_⟩ := w.exists
    have k : 1≤j.val.card := ((G.valid j).2 v b).ge.trans (card_le_card inter_subset_left)
    rw [←u j];exact_mod_cast k
  have d : Fsum (mean G.states p) = m * entropy p := z f0
  unfold D
  rw [d,←g,W_sub,r,Bsum,z b0]
  have l := mul_le_mul_of_nonneg_left (potts_le w (s.states_le a b)) (sub_nonneg.mpr y)
  linarith

theorem small (a : G.verts.card≤4) (b : v∈G.verts) (h : x∈hull G.states) :
    G.D x ≤ κ₀ * G.W v x := by
  let i : Fin G.verts.card := ⟨0,card_pos.mpr ⟨v,b⟩⟩
  apply reduce rfl b i (by linarith [interval.1]) _ h
  exact fun _ u => (full_simple _).low (by simpa using a) (by simp) u

end Net
end
end MatchingEntropy
