import Article.Conditional
import Article.Edmonds

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

variable {S : Finset V} {p : G.states→ℝ}

theorem tight_support (a : Prob p) (h : S⊆G.verts) (o : Odd S.card)
    (t : ∑ e∈G.cut S,mean G.states p e=1)
    (m) (u : p m≠0) : (m.val ∩ G.cut S).card=1 := by
  rw [mean_sum] at t
  have g (i : G.states) (_ : i∈univ) : p i ≤ p i * (i.val ∩ G.cut S).card :=
    le_mul_of_one_le_right (a.nonneg _) (by exact_mod_cast G.odd_cut (G.valid i) h o)
  have r := (sum_eq_sum_iff_of_le g).mp (a.total.trans t.symm) m (mem_univ _)
  have d := mul_left_cancel₀ u ((mul_one (p m)).trans r)
  exact_mod_cast d.symm

namespace Split
variable {A R : Net V E} {I : Finset E}
omit [Fintype E] in
theorem child (s : G.Split A R I) (m : G.states) (b : (m.val ∩ I).card=1) :
    m.val ∩ A.live ∈ A.states := by
  rw [state]
  refine ⟨inter_subset_right,?_⟩
  intro v hv
  rw [inter_assoc,inter_eq_right.mpr (A.star_sub hv)]
  rcases s.proj v hv with e|⟨w,t,e⟩
  · rw [e,b]
  rw [e];exact (G.valid m).2 _ t

omit [Fintype E] in
theorem projection (s : G.Split A R I) (a : Prob p)
    (b : ∀ m,p m≠0 → (m.val∩I).card=1) :
    ∃ f : G.states→A.states,(∀ m,p m≠0 → (f m).val=m.val∩A.live) ∧
      mean A.states (push p f)=mask A.live (mean G.states p) := by
  obtain ⟨i,u⟩ := a.exists
  let f (m : G.states) : A.states :=
    if h : p m≠0 then ⟨_,s.child m (b m h)⟩ else ⟨_,s.child i (b i u)⟩
  have k (m) (h : p m≠0) : (f m).val=m.val∩A.live := by simp [f,h]
  refine ⟨f,k,?_⟩
  ext e
  rw [point,recode (g:=Subtype.val) k]
  by_cases c : e∈A.live
  · simp only [coord,mem_inter,c,and_true,mask,↓reduceIte,point]
  simp [coord,c,mask]

theorem upper (s : G.Split A R (G.cut S)) (h : S⊆G.verts) (o : Odd S.card)
    (a : Prob p) (t : ∑ e∈G.cut S,mean G.states p e=1) :
    entropy p ≤ H A.states (mask A.live (mean G.states p)) +
     H R.states (mask R.live (mean G.states p)) - entropy (mask (G.cut S) (mean G.states p)) := by
  have b := tight_support a h o t
  obtain ⟨f,u,m⟩ := s.projection a b
  obtain ⟨g,w,l⟩ := s.swap.projection a b
  have d : Common (push p f) (push p g) (tag s.root) (tag s.other)
      (mask (G.cut S) (mean G.states p)) :=
    ⟨pushed a _,pushed a _,tag_law _ m,tag_law _ l⟩
  have k (i) (j : p i≠0) : tag s.root (f i)=tag s.other (g i) := by
    apply Finset.singleton_injective
    rw [←tag_eq s.root (f i),←tag_eq s.other (g i),u i j,w i j,←s.meet]
    ext;simp
  have r (i) (j : p i≠0) : (f i).val ∪ (g i).val=i.val := by
    rw [u i j,w i j,←inter_union_distrib_left,s.join,inter_eq_left.mpr (G.valid i).1]
  have e := conditional_entropy a d k (fun i j hi hj x y =>
    Subtype.ext ((r i hi).symm.trans (by rw [x,y,r j hj])))
  rw [←m,←l]
  exact e.trans (sub_le_sub (add_le_add (below _ d.left) (below _ d.right)) le_rfl)

theorem exact_D (s : G.Split A R (G.cut S)) (h : S⊆G.verts) (o : Odd S.card)
    (a : x∈hull G.states) (t : ∑ e∈G.cut S,x e=1) :
    G.D x = A.D (mask A.live x) + R.D (mask R.live x) := by
  obtain ⟨p,k,rfl,z⟩ := attains _ a
  obtain ⟨f,_,m⟩ := s.projection k (tight_support k h o t)
  obtain ⟨g,_,l⟩ := s.swap.projection k (tight_support k h o t)
  refine le_antisymm (s.D_sub (necessary a) ⟨_,pushed k _,m⟩ ⟨_,pushed k _,l⟩) ?_
  have b := s.upper h o k t
  rw [z] at b
  change _ ≤ _ + _ - Fsum _ at b
  have r : Fsum (mask A.live (mean _ p)) + Fsum (mask R.live (mean _ p)) =
      Fsum (mean _ p) + Fsum (mask (G.cut S) (mean _ p)) := s.add (necessary a) f0
  unfold D;linarith
end Split

end Net
end
end MatchingEntropy
