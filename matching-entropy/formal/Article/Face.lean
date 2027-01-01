import Article.Distance

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

variable {v : V} {A : G.states} {p : G.states →ℝ}

omit [Fintype E] in
theorem sure (a : Prob p) {e} (h : mean G.states p e=1) {i} (t : p i≠0) : e∈i.val := by
  by_contra q
  have m := new_small a e (A:=i) q
  rw [h,deficit] at m
  linarith [(a.nonneg i).lt_of_ne t.symm]

omit [Fintype E] in
theorem combine (s : G.Simple) (b : G.verts.card=6) {M N : G.states}
    {e i} (z : e≠i) (a : e∈M.val) (c : i∈M.val) (d : e∈N.val) (f : i∈N.val) : M=N := by
  by_contra w
  have r := s.apart (G.valid M) (G.valid N) (fun t => w (Subtype.ext t))
  have m := G.size (G.valid M)
  have k := card_sdiff_add_card_inter M.val N.val
  have l := card_le_card (show {e,i} ⊆ M.val∩N.val from
    insert_subset (mem_inter.mpr ⟨a,d⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨c,f⟩)))
  rw [card_pair z] at l
  omega

omit [Fintype E] in
theorem fixed_law (s : G.Simple) (b : G.verts.card=6) (a : Prob p)
    {e} (h : mean G.states p e=1) {i} (w : e≠i) (M : G.states)
    (u : e∈M.val) (v : i∈M.val) :
    mean G.states p i = p M := by
  rw [line]
  refine sum_eq_single_of_mem M (mem_filter.mpr ⟨mem_univ _,v⟩) ?_
  intro N hN t
  exact Classical.byContradiction fun j => t (combine s b w (sure a h j) (mem_filter.mp hN).2 u v)

omit [Fintype E] in
theorem fixed_max (s : G.Simple) (b : G.verts.card=6) (a : Prob p)
    {e} (h : mean G.states p e=1) : H G.states (mean G.states p)=entropy p := by
  obtain ⟨q,r,m,g⟩ := attains _ (show mean G.states p∈hull G.states from ⟨_,a,rfl⟩)
  rw [←g]
  apply congrArg entropy
  ext M
  have t : mean G.states q e=1 := by rw [m,h]
  by_cases u : e∈M.val
  · have i := G.size (G.valid M)
    obtain ⟨j,k⟩ := card_pos.mp (show 0<(M.val.erase e).card by rw [card_erase_of_mem u];omega)
    obtain ⟨z,y⟩ := mem_erase.mp k
    rw [←fixed_law s b r t z.symm M u y,←fixed_law s b a h z.symm M u y,m]
  rw [not_not.mp (mt (sure r t (i:=M)) u),not_not.mp (mt (sure a h (i:=M)) u)]

omit [Fintype E] in
theorem fixed_read (s : G.Simple) (b : G.verts.card=6) (a : Prob p)
    {e} (h : mean G.states p e=1) {i} (w : e≠i) {f : ℝ→ℝ} (z : f 0=0) :
    f (mean G.states p i) = mean G.states (fun j => f (p j)) i := by
  by_cases q : ∃ m : G.states,p m≠0 ∧ i∈m.val
  · obtain ⟨m,u,v⟩ := q
    have j := sure a h u
    rw [fixed_law s b a h w m j v,line]
    symm
    refine sum_eq_single_of_mem m (mem_filter.mpr ⟨mem_univ _,v⟩) ?_
    intro N hN t
    have y : p N=0 := Classical.byContradiction fun l =>
      t (combine s b w (sure a h l) (mem_filter.mp hN).2 j v)
    rw [y,z]
  have r (m : G.states) (k : m∈univ.filter fun j : G.states => i∈j.val) : p m=0 :=
    Classical.byContradiction fun v => q ⟨m,v,(mem_filter.mp k).2⟩
  rw [line,line,sum_eq_zero r,z,sum_eq_zero (fun j hj => by rw [r j hj,z])]

end Net
end
end MatchingEntropy
