import Width.Guard
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

namespace Width.GuardGrowth

variable {A S : Type*}

private theorem split_last {E : Edges A S} {s v : S} {i : ℕ} {p : Path A S}
    (hp : p.length = i + 1) (h : Walk E 0 s p v) :
    ∃ (q : Path A S) (u : S) (a : A), p = q ++ [(a,v)] ∧ q.length = i ∧
      Walk E 0 s q u ∧ E i u a v := by
  rcases p.eq_nil_or_concat' with rfl | ⟨q, ⟨a,w⟩, rfl⟩
  · simp at hp
  · have hq : q.length = i := by simpa using hp
    obtain ⟨u, hpre, hlast⟩ := walk_split h
    have he : E i u a w ∧ w = v := by simpa [Walk, hq] using hlast
    obtain ⟨he, rfl⟩ := he
    exact ⟨q, u, a, rfl, hq, hpre, he⟩

theorem reachable_update {E : Edges A S} {s v : S} {i : ℕ} :
    Reachable E s (i + 1) v ↔ ∃ u a, Reachable E s i u ∧ E i u a v := by
  constructor
  · rintro ⟨p, hp, hw⟩
    obtain ⟨q,u,a,_,hq,hQ,he⟩ := split_last hp hw
    exact ⟨u,a,⟨q,hq,hQ⟩,he⟩
  · rintro ⟨u,a,⟨p,hp,hP⟩,he⟩
    exact ⟨_,by simp [hp],walk_snoc hp hP he⟩

private theorem confusable_last {r : A → A → Prop} {p q : Path A S}
    {a b : A} {u v : S} (h : Confusable r (p ++ [(a,u)]) (q ++ [(b,v)])) :
    Confusable r p q ∧ r a b := by
  have h' := List.rel_reverse h
  simp only [Confusable, word, List.map_append, List.map_cons, List.map_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append] at h h'
  obtain ⟨hab, hpre⟩ := List.forall₂_cons.mp h'
  exact ⟨by simpa [Confusable, word] using List.rel_reverse hpre, hab⟩

/-- Exact update of the conflict relation, including first divergence through
distinct transitions reading the same letter. -/
theorem guard_update {r : A → A → Prop} {E : Edges A S} {s x y : S} {i : ℕ}
    (hr : ∀ a, r a a) :
    Guard r E s (i + 1) x y ↔ ∃ u v a b,
      Reachable E s i u ∧ E i u a x ∧ E i v b y ∧ r a b ∧
      (Guard r E s i u v ∨ (u = v ∧ (a,x) ≠ (b,y))) := by
  constructor
  · rintro ⟨p,q,hp,hq,hP,hQ,hne,hconf⟩
    obtain ⟨p',u,a,rfl,hp',hP',h₁⟩ := split_last hp hP
    obtain ⟨q',v,b,rfl,hq',hQ',h₂⟩ := split_last hq hQ
    obtain ⟨hpre, hab⟩ := confusable_last hconf
    refine ⟨u,v,a,b,⟨p',hp',hP'⟩,h₁,h₂,hab,?_⟩
    by_cases he : p' = q'
    · subst q'
      exact Or.inr ⟨walk_end_unique hP' hQ', fun hl => hne (by rw [hl])⟩
    · exact Or.inl ⟨p',q',hp',hq',hP',hQ',he,hpre⟩
  · rintro ⟨u,v,a,b,hu,h₁,h₂,hab,hG | ⟨rfl,hne⟩⟩
    · obtain ⟨p,q,hp,hq,hP,hQ,hne,hconf⟩ := hG
      refine ⟨p ++ [(a,x)], q ++ [(b,y)], by simp [hp], by simp [hq],
        walk_snoc hp hP h₁, walk_snoc hq hQ h₂, ?_,
        confusable_append hconf (.cons hab .nil)⟩
      exact fun h => hne (List.append_inj h (hp.trans hq.symm)).1
    · exact guard_step hr hu (Or.inl rfl) h₁ h₂ hab (fun h => hne (Prod.mk.inj h).2)

theorem code_of_no_final_conflict {r : A → A → Prop} {E : Edges A S} {s t : S} {n : ℕ}
    (hr : ∀ a, r a a) (h : ¬ Guard r E s n t t) : Code r E n s t := by
  have he : ∀ {p q : Path A S}, p.length = n → q.length = n →
      Walk E 0 s p t → Walk E 0 s q t → Confusable r p q → p = q := by
    intro p q hp hq hP hQ hconf
    by_contra hne
    exact h ⟨p,q,hp,hq,hP,hQ,hne,hconf⟩
  refine ⟨?_, fun hp hq hP hQ hconf => congrArg word (he hp hq hP hQ hconf)⟩
  intro p q hp hq hP hQ hw
  apply he hp hq hP hQ
  simpa only [Confusable, hw] using confusable_self hr q

end Width.GuardGrowth
