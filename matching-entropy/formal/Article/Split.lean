import Article.Clip

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

structure Split (G A B : Net V E) (I : Finset E) : Prop where
  join : A.live ∪ B.live = G.live
  meet : A.live ∩ B.live = I
  root : ∃ v∈A.verts, A.star v = I
  other : ∃ v∈B.verts, B.star v = I
  lift : ∀ v∈G.verts, (∃ w∈A.verts,G.star v=A.star w) ∨ (∃ w∈B.verts,G.star v=B.star w)
  proj : ∀ v∈A.verts, A.star v=I ∨ ∃ w∈G.verts, A.star v=G.star w
  dual : ∀ v∈B.verts, B.star v=I ∨ ∃ w∈G.verts, B.star v=G.star w

variable {A B : Net V E} {I : Finset E}

omit [Fintype E] in
theorem Split.swap (a : Split G A B I) : Split G B A I :=
  ⟨(union_comm _ _).trans a.join,(inter_comm _ _).trans a.meet,
    a.other,a.root,fun v hv => (a.lift v hv).symm,a.dual,a.proj⟩

theorem splitting {S : Finset V} (hs : S⊆G.verts) {z w : V}
    (hz : z∉S) (hw : w∉G.verts \ S) :
    G.Split (G.clip hs hz) (G.clip sdiff_subset hw) (G.cut S) := by
  constructor
  · ext e
    have r := G.ends_split hs e
    rw [G.active] at r
    rw [mem_union,clip_live,clip_live]
    split at r
    next a => simp only [a,iff_true];omega
    next a => simp only [a,iff_false];omega
  · ext e
    have r := G.ends_split hs e
    rw [G.active] at r
    rw [mem_inter,clip_live,clip_live,crossing]
    split at r <;> omega
  · exact ⟨z,mem_insert_self _ _,G.clip_root _ _⟩
  · exact ⟨w,mem_insert_self _ _,(G.clip_root _ _).trans (G.complement hs)⟩
  · intro v hv
    by_cases h : v∈S
    · exact Or.inl ⟨v,mem_insert_of_mem h,(G.clip_star _ _ h).symm⟩
    have a := mem_sdiff.mpr ⟨hv,h⟩
    exact Or.inr ⟨v,mem_insert_of_mem a,(G.clip_star _ _ a).symm⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl|b
    · exact Or.inl (G.clip_root _ _)
    exact Or.inr ⟨v,hs b,G.clip_star _ _ b⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl|b
    · exact Or.inl ((G.clip_root _ _).trans (G.complement hs))
    exact Or.inr ⟨v,sdiff_subset b,G.clip_star _ _ b⟩

theorem children (h : G.Poly x) {S : Finset V} (a : G.Proper S) (t : ∑ e∈G.cut S,x e=1)
    {v} (hv : v∈S) :
    ∃ (A B : Net V E) (w : V),G.Split A B (G.cut S) ∧
      A.verts.card<G.verts.card ∧ B.verts.card<G.verts.card ∧
      A.Poly (mask A.live x) ∧ B.Poly (mask B.live x) ∧
      v∈A.verts ∧ G.star v=A.star v ∧ w∈B.verts ∧ B.star w=G.cut S := by
  obtain ⟨hs,o,i,j⟩ := a
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G.verts \ S).card by omega)
  have b := (mem_sdiff.mp hz).2
  have d : v∉G.verts \ S := by simp [hv]
  have m := card_sdiff_add_card_eq_card hs
  refine ⟨_,_,v,splitting hs b d,?_,?_,G.clip_poly hs b h o t,
    G.clip_poly sdiff_subset d h (odd_of_compl hs o (even_order h))
      (by rw [G.complement hs,t]),mem_insert_of_mem hv,(G.clip_star _ _ hv).symm,
      mem_insert_self _ _,(G.clip_root _ _).trans (G.complement hs)⟩
  · rw [clip_verts,card_insert_of_notMem b];omega
  rw [clip_verts,card_insert_of_notMem d];omega

theorem split_exists (h : G.Poly x) (u : ¬G.Slack x) {v} (hv : v∈G.verts) :
    ∃ S,G.Proper S ∧ (∑ e∈G.cut S,x e)=1 ∧ v∈S := by
  unfold Slack at u
  push Not at u
  obtain ⟨S,a,b⟩ := u
  have t := le_antisymm b (h.odd S a.1 a.2.1)
  by_cases j : v∈S
  · exact ⟨S,a,t,j⟩
  exact ⟨_,a.other (even_order h),by rw [G.complement a.1,t],mem_sdiff.mpr ⟨hv,j⟩⟩

end Net
end
end MatchingEntropy
