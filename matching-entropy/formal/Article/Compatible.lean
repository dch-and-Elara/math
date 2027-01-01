import Article.Split
import Article.Join
import Article.Realize

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G A R : Net V E} {I M N : Finset E} {x : E→ℝ}

def Root (A : Net V E) (I : Finset E) := ∃ v∈A.verts, A.star v=I

theorem pick (a : A.Root I) (m : A.states) : ∃ i, m.val ∩ I = {i} := by
  obtain ⟨v,h,rfl⟩ := a
  exact card_eq_one.mp ((A.valid m).2 v h)

def tag (a : A.Root I) (m : A.states) : E := (pick a m).choose

theorem tag_eq (a : A.Root I) (m : A.states) : m.val ∩ I = {tag a m} :=
  (pick a m).choose_spec

theorem tag_law (a : A.Root I) {p : A.states→ℝ} (y : mean A.states p = mask A.live x) :
    push p (tag a) = mask I x := by
  ext e
  have t (m : A.states) : tag a m=e ↔ e∈m.val ∧ e∈I := by
    rw [←mem_inter,tag_eq,mem_singleton,eq_comm]
  by_cases b : e∈I
  · have c : e∈A.live := by
      obtain ⟨v,h,rfl⟩ := a
      exact A.star_sub h b
    have z := congrFun y e
    rw [line] at z
    simpa [push,t,b,mask,c] using z
  simp [push,t,b,mask]

namespace Split
variable (a : G.Split A R I)
include a

theorem recover (h : M⊆A.live) (k : N⊆R.live) (t : M∩I=N∩I) :
    (M∪N)∩A.live=M := by
  ext e
  rw [mem_inter,mem_union]
  have c : e∈M∩I ↔ e∈N∩I := by rw [t]
  rw [←a.meet] at c
  simp only [mem_inter] at c
  have i := @h e; have j := @k e
  tauto

theorem union_valid (m : A.states) (n : R.states) (t : tag a.root m=tag a.other n) :
    m.val ∪ n.val ∈ G.states := by
  have h := A.valid m
  have k := R.valid n
  have u : m.val∩I=n.val∩I := by rw [tag_eq a.root,tag_eq a.other,t]
  rw [state]
  refine ⟨by rw [←a.join]; exact union_subset_union h.1 k.1,?_⟩
  intro v hv
  rcases a.lift v hv with ⟨w,g,b⟩|⟨w,g,b⟩
  · rw [b,←inter_eq_right.mpr (A.star_sub g),←inter_assoc,
      a.recover h.1 k.1 u];exact h.2 _ g
  rw [b,union_comm,←inter_eq_right.mpr (R.star_sub g),←inter_assoc,
    a.swap.recover k.1 h.1 u.symm];exact k.2 _ g

theorem union_inj (m m' : A.states) (n n' : R.states)
    (t : tag a.root m=tag a.other n) (t' : tag a.root m'=tag a.other n')
    (e : m.val∪n.val = m'.val∪n'.val) : (m,n)=(m',n') := by
  have u : m.val∩I=n.val∩I := by rw [tag_eq a.root,tag_eq a.other,t]
  have v : m'.val∩I=n'.val∩I := by rw [tag_eq a.root,tag_eq a.other,t']
  have h := a.recover (A.valid m).1 (R.valid n).1 u
  have k := a.swap.recover (R.valid n).1 (A.valid m).1 u.symm
  rw [e,a.recover (A.valid m').1 (R.valid n').1 v] at h
  rw [union_comm,e,union_comm,a.swap.recover (R.valid n').1 (A.valid m').1 v.symm] at k
  exact Prod.ext (Subtype.ext h.symm) (Subtype.ext k.symm)

theorem entry (m : A.states) (n : R.states) (t : tag a.root m=tag a.other n)
    {e} (he : e∈A.live) : coord (m.val ∪ n.val) e = coord m.val e := by
  have u : m.val∩I=n.val∩I := by rw [tag_eq a.root,tag_eq a.other,t]
  have k := a.recover (A.valid m).1 (R.valid n).1 u
  have i : e∈m.val∪n.val ↔ e∈m.val := by
    simpa [he] using (show e∈(m.val∪n.val)∩A.live ↔ e∈m.val by rw [k])
  simp [coord,i]

end Split
end Net

end
end MatchingEntropy
