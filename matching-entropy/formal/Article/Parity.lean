import Article.Fraction

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} {s : Finset E} {v : V} {y : E→ℝ}

def Spike (G : Net V E) (s : Finset E) (v : V) (y : E→ℝ) :=
  ∀ w∈G.nodes s, ∃ e f, e≠f ∧ s∩G.star w={e,f} ∧
        y e + y f = if w=v then 1 else 0

def atLevel (s : Finset E) (y : E→ℝ) (r : ℝ) := s.filter fun i => y i=r

theorem at_count {w : V} {e f : E} (n : e≠f) (i : s∩G.star w={e,f}) (r : ℝ) :
    (atLevel s y r ∩ G.star w).card =
      (if y e = r then 1 else 0) + (if y f=r then 1 else 0) := by
  have k : atLevel s y r ∩ G.star w = (s∩G.star w).filter fun j => y j=r := by
    ext;simp [atLevel];tauto
  rw [k,i,card_filter]
  rw [sum_insert (by simp [n]),sum_singleton]

theorem level_total (k : s⊆G.live) (y : E→ℝ) (r) :
    ∑ w∈G.nodes s,(atLevel s y r ∩ G.star w).card = 2*(atLevel s y r).card := by
  rw [sum_subset (show G.nodes s ⊆ G.verts from filter_subset _ _) _,
    G.degree_sum (s:=atLevel s y r) ((filter_subset _ _).trans k)]
  intro w hw g
  apply card_eq_zero.mpr
  exact not_nonempty_iff_eq_empty.mp (by
    rintro ⟨i,hi⟩
    obtain ⟨a,b⟩ := mem_inter.mp hi
    exact g (mem_filter.mpr ⟨hw,i,mem_inter.mpr ⟨(mem_filter.mp a).1,b⟩⟩))

theorem Spike.same (h : G.Spike s v y) (k : s⊆G.live) (hv : v∈G.nodes s)
    {e f} (n : e≠f) (i : s∩G.star v={e,f}) (a : y e+y f=1) : y e=y f := by
  have b (r : ℝ) (w) (hw : w∈(G.nodes s).erase v) :
      (atLevel s y r ∩ G.star w).card = (atLevel s y (-r) ∩ G.star w).card := by
    obtain ⟨g,t,d,l,u⟩ := h w (mem_erase.mp hw).2
    rw [ite_eq_right (mem_erase.mp hw).1] at u
    rw [at_count d l,at_count d l,add_comm]
    have a : y g=r ↔ y t= -r := by constructor <;> intro <;> linarith
    have b : y t=r ↔ y g= -r := by constructor <;> intro <;> linarith
    simp only [a,b]
  have d := sum_congr rfl (b (y e))
  have z (r) := level_total k y r
  have u := z (y e)
  have w := z (-y e)
  rw [←sum_erase_add _ _ hv,at_count n i] at u w
  by_contra q
  by_cases c : y e=0
  · have f0 : y f≠0 := by linarith
    -- compare the nonzero level instead
    have t : y f ≠ -y f := by linarith
    have u1 := z (y f)
    have w1 := z (-y f)
    rw [←sum_erase_add _ _ hv,at_count n i] at u1 w1
    have d1 := sum_congr rfl (b (y f))
    simp only [q,show y e≠-y f from by linarith,t,↓reduceIte] at u1 w1
    omega
  simp only [Ne.symm q,show y f≠-y e from by linarith,show y e≠-y e from by intro u;apply c;linarith,↓reduceIte] at u w
  omega
end Net

end
end MatchingEntropy
