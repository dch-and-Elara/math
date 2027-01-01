import Article.Supply

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

variable {H : Finset (Finset I)} {A : Lists I B}

omit [Fintype I] [Fintype B] in
theorem merge_route (h : Route A x K) (k : Route A x L) (n : Disjoint K L) :
    Route A x (K∪L) := by
  obtain ⟨p,u,e,v⟩ := h
  obtain ⟨q,w,f,g⟩ := k
  let y := fun i => if i∈K then u i else w i
  refine ⟨p.mono subset_union_left,y,?_,?_⟩
  · funext b
    have t : content K y b = content K u b :=
      sum_congr rfl fun i hi => by simp [y,hi]
    have j : content L y b = content L w b :=
      sum_congr rfl fun i hi => by simp [y,disjoint_right.mp n hi]
    have r (z : Word I B) : content (K∪L) z b = content K z b+content L z b := sum_union n
    rw [r,r,e,f,t,j]
  intro i hi
  rcases mem_union.mp hi with m|m
  · simpa [y,m] using v _ m
  simpa [y,disjoint_right.mp n m] using g _ m

omit [Fintype I] [Fintype B] in
theorem Routes.merge (r : Routes R x A H) (sz : 2 ≤ H.card) :
    ∃ U : Finset (Finset I), Routes R x A U ∧ U.card+1=H.card ∧ U.biUnion id=H.biUnion id := by
  obtain ⟨K,h,L,g,n⟩ := one_lt_card.mp sz
  let T := (H.erase K).erase L
  have tm {V} (p : V∈T) : V∈H ∧ V≠K ∧ V≠L :=
    ⟨(mem_erase.mp (mem_erase.mp p).2).2,(mem_erase.mp (mem_erase.mp p).2).1,(mem_erase.mp p).1⟩
  have dl (V) (p : V∈T) : Disjoint V (K∪L) :=
    disjoint_union_right.mpr ⟨r.dis _ (tm p).1 K h (tm p).2.1,r.dis _ (tm p).1 L g (tm p).2.2⟩
  have nt : K∪L∉T := by
    intro u
    obtain ⟨i,hi⟩ := (r.valid K h).1
    have v : i∈K∪L := mem_union_left _ hi
    exact disjoint_left.mp (dl _ u) v v
  refine ⟨insert (K∪L) T,⟨?_,?_,?_⟩,?_,?_⟩
  · intro V m
    rcases mem_insert.mp m with rfl|p
    · exact union_subset (r.sub K h) (r.sub L g)
    exact r.sub _ (tm p).1
  · intro V m
    rcases mem_insert.mp m with rfl|p
    · exact merge_route (r.valid _ h) (r.valid _ g) (r.dis _ h _ g n)
    exact r.valid _ (tm p).1
  · intro V v W w e
    rcases mem_insert.mp v with rfl|p <;> rcases mem_insert.mp w with rfl|q
    · contradiction
    · exact (dl _ q).symm
    · exact dl _ p
    exact r.dis _ (tm p).1 _ (tm q).1 e
  · have u := card_erase_add_one h
    have v : T.card+1=(H.erase K).card := card_erase_add_one (mem_erase.mpr ⟨n.symm,g⟩)
    rw [card_insert_of_notMem nt];omega
  rw [biUnion_insert]
  have e : H=insert K (insert L T) := by
    unfold T;rw [insert_erase (mem_erase.mpr ⟨n.symm,g⟩),insert_erase h]
  conv_rhs => rw [e,biUnion_insert,biUnion_insert]
  simp only [id_eq,union_assoc]

omit [Fintype I] [Fintype B] in
theorem Routes.extra_wire {c : G} (r : Routes R x A H) (n : H.card=d+1) (g : 2≤d)
    (torsion : c+c=0) :
    ∃ K : Finset I, ∃ E : Finset I → Finset I, K⊆R ∧ K.card=d ∧ Wiring H K E c := by
  obtain ⟨W,h⟩ := card_pos.mp (show 0<H.card by omega)
  have u : Routes R x A (H.erase W) :=
    ⟨fun i m => r.sub _ (mem_erase.mp m).2,fun i m => r.valid _ (mem_erase.mp m).2,
      fun i m j k => r.dis _ (mem_erase.mp m).2 _ (mem_erase.mp k).2⟩
  obtain ⟨K,F,s,k,t⟩ := u.one_wire (1:ℤ)
  rw [card_erase_of_mem h,n,Nat.add_sub_cancel] at k
  obtain ⟨p,a,q,b,e⟩ := one_lt_card.mp (g.trans k.ge)
  let E := fun U => if U=W then ({p,q}:Finset I) else F U
  have z (T) (m : T∈H.erase W) : E T=F T := ite_eq_right (mem_erase.mp m).1
  have low (T) (m : T∈H.erase W) : (E T).card=1 := by
    rw [z _ m]
    exact le_antisymm (t.single (by decide) _ m) (card_pos.mpr (ne_empty_iff_nonempty.mp (t.ne _ m)))
  refine ⟨K,E,s,k,?_,?_,?_,fun v => (v torsion).elim,?_⟩
  · intro U l V m eq
    by_cases i : U=W
    · by_contra ne
      have v := low V (mem_erase.mpr ⟨fun a => ne (i.trans a.symm),m⟩)
      rw [←eq,i,show E W={p,q} from ite_eq_left rfl,card_pair e] at v
      omega
    have j : V≠W := by
      intro a
      have v := low U (mem_erase.mpr ⟨i,l⟩)
      rw [eq,a,show E W={p,q} from ite_eq_left rfl,card_pair e] at v
      omega
    rw [show E U=F U from ite_eq_right i,show E V=F V from ite_eq_right j] at eq
    exact t.inj (mem_erase.mpr ⟨i,l⟩) (mem_erase.mpr ⟨j,m⟩) eq
  · intro T m
    by_cases a : T=W
    · simp [E,a]
    rw [show E T=F T from ite_eq_right a]
    exact t.ne _ (mem_erase.mpr ⟨a,m⟩)
  · intro T m
    by_cases v : T=W
    · rw [v,show E W={p,q} from ite_eq_left rfl]
      exact insert_subset a (singleton_subset_iff.mpr b)
    rw [show E T=F T from ite_eq_right v]
    exact t.contained _ (mem_erase.mpr ⟨v,m⟩)
  intro i l
  obtain ⟨T,v,d⟩ := t.basis i l
  exact ⟨T,(mem_erase.mp v).2,(z _ v).trans d⟩

end
end Multislice
