import Width.Model

namespace Width

variable {A S : Type*}

def Reachable (E : Edges A S) (s : S) (i : ℕ) (u : S) : Prop :=
  ∃ p : Path A S, p.length = i ∧ Walk E 0 s p u

def Productive (E : Edges A S) (n : ℕ) (t : S) (i : ℕ) (u : S) : Prop :=
  ∃ p : Path A S, i + p.length = n ∧ Walk E i u p t

/-- This uses witnesses to confusability of prefix paths. It is stronger
    than testing two selected words representing the source states. -/
def Guard (r : A → A → Prop) (E : Edges A S) (s : S) (i : ℕ) (u v : S) : Prop :=
  ∃ p q : Path A S, p.length = i ∧ q.length = i ∧
    Walk E 0 s p u ∧ Walk E 0 s q v ∧ p ≠ q ∧ Confusable r p q

theorem guard_no_loop {r : A → A → Prop} {E : Edges A S}
    {n i : ℕ} {s t u : S} (C : Code r E n s t) (hrefl : ∀ a, r a a)
    (hu : Productive E n t i u) : ¬ Guard r E s i u u := by
  rintro ⟨p,q,hp,hq,hP,hQ,hne,hconf⟩
  obtain ⟨f,hf,hF⟩ := hu
  exact hne (prefix_eq_of_confusable C hrefl hp hq hf hP hQ hF hconf)

theorem walk_snoc {E : Edges A S} {s u v : S} {p : Path A S} {a : A} {i : ℕ}
    (hp : p.length = i) (hP : Walk E 0 s p u) (h : E i u a v) :
    Walk E 0 s (p ++ [(a,v)]) v :=
  walk_append hP (by simpa [Walk, hp] using h)

/-- Two distinct confusable transition triples induce a next-cut conflict. -/
theorem guard_step {r : A → A → Prop} {E : Edges A S} {s u v u' v' : S}
    {a b : A} {i : ℕ} (hrefl : ∀ a, r a a) (hu : Reachable E s i u)
    (hsource : u = v ∨ Guard r E s i u v)
    (h₁ : E i u a u') (h₂ : E i v b v') (hab : r a b)
    (hne : (u,a,u') ≠ (v,b,v')) : Guard r E s (i+1) u' v' := by
  have extend : ∀ {p q : Path A S}, p.length = i → q.length = i →
      Walk E 0 s p u → Walk E 0 s q v → Confusable r p q →
      Guard r E s (i+1) u' v' := by
    intro p q hp hq hP hQ hconf
    refine ⟨p ++ [(a,u')], q ++ [(b,v')], by simp [hp], by simp [hq],
      walk_snoc hp hP h₁, walk_snoc hq hQ h₂, ?_, ?_⟩
    · intro heq
      obtain ⟨hprefix, hlast⟩ := List.append_inj heq (hp.trans hq.symm)
      have hsource' := walk_end_unique hP (hprefix ▸ hQ)
      have hlast' : (a,u') = (b,v') := List.cons.inj hlast |>.1
      exact hne (Prod.ext hsource' hlast')
    · exact confusable_append hconf (List.Forall₂.cons hab List.Forall₂.nil)
  rcases hsource with huv | ⟨p,q,hp,hq,hP,hQ,_,hconf⟩
  · subst v
    obtain ⟨p,hp,hP⟩ := hu
    exact extend hp hp hP hP (confusable_self hrefl p)
  · exact extend hp hq hP hQ hconf

theorem transition_targets_adjacent {r : A → A → Prop} {E : Edges A S}
    {n i : ℕ} {s t u v u' v' : S} {a b : A}
    (C : Code r E n s t) (hrefl : ∀ a, r a a)
    (hu : Reachable E s i u) (hu' : Productive E n t (i+1) u')
    (hsource : u = v ∨ Guard r E s i u v)
    (h₁ : E i u a u') (h₂ : E i v b v') (hab : r a b)
    (hne : (u,a,u') ≠ (v,b,v')) : u' ≠ v' ∧ Guard r E s (i+1) u' v' := by
  have h := guard_step hrefl hu hsource h₁ h₂ hab hne
  refine ⟨?_, h⟩
  rintro rfl
  exact guard_no_loop C hrefl hu' h

end Width
