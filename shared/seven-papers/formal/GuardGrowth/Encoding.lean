import GuardGrowth.Run

namespace Width.GuardGrowth

open scoped Classical

variable {A S : Type*} [Fintype A] [Fintype S]

/-- The ordinary trimmed model, for states and edges used before the final
layer. An unused state name in the finite state type is allowed. -/
structure Trimmed (E : Edges A S) (s t : S) (n : ℕ) : Prop where
  productive : ∀ i ≤ n, ∀ u, Reachable E s i u → Productive E n t i u
  source : ∀ i < n, ∀ u a v, E i u a v → Reachable E s i u

noncomputable def encodeTemplate (E : Edges A S) (i : ℕ) : Template A S :=
  Finset.univ.filter (fun p => E i p.1 p.2.1 p.2.2)

theorem encodeTemplate_edges (E : Edges A S) : templateEdges (encodeTemplate E) = E := by
  funext i u a v
  simp [templateEdges, encodeTemplate]

noncomputable def encodeSnapshot (r : A → A → Prop) (E : Edges A S) (s : S)
    (i : ℕ) : Snapshot S :=
  (Finset.univ.filter (Reachable E s i), Finset.univ.filter (fun p => Guard r E s i p.1 p.2))

theorem code_encodes_run {r : A → A → Prop} {E : Edges A S} {s t : S} {n : ℕ}
    (C : Code r E n s t) (hr : ∀ a, r a a) (ht : Trimmed E s t n) :
    Run r s t n (encodeSnapshot r E s) (encodeTemplate E) := by
  constructor
  · apply Prod.ext
    · ext u
      simp only [encodeSnapshot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨p,hp,hP⟩
        simp only [List.length_eq_zero_iff] at hp
        subst p
        exact hP.symm
      · rintro rfl
        exact ⟨[],rfl,rfl⟩
    · ext ⟨u,v⟩
      simp only [encodeSnapshot, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨p,q,hp,hq,_,_,hne,_⟩
      simp only [List.length_eq_zero_iff] at hp hq
      exact hne (hp.trans hq.symm)
  · have hs : Reachable E s 0 s := ⟨[],rfl,rfl⟩
    have hfin : Reachable E s n t := by
      obtain ⟨p,hp,hP⟩ := ht.productive 0 n.zero_le s hs
      exact ⟨p,by simpa using hp,hP⟩
    have honly (u : S) (hu : Reachable E s n u) : u = t := by
      obtain ⟨p,hp,hP⟩ := ht.productive n le_rfl u hu
      have hnil : p = [] := List.length_eq_zero_iff.mp (by omega)
      subst p
      exact hP
    apply Prod.ext
    · ext u
      simpa only [encodeSnapshot, initial, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] using
        (show Reachable E s n u ↔ u = t from ⟨honly u, fun h => h ▸ hfin⟩)
    · ext ⟨u,v⟩
      simp only [encodeSnapshot, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro h
      have hh := h
      obtain ⟨p,q,hp,hq,hP,hQ,_,_⟩ := hh
      have hu := honly u ⟨p,hp,hP⟩
      have hv := honly v ⟨q,hq,hQ⟩
      subst u
      subst v
      exact guard_no_loop C hr (⟨[],by simp,rfl⟩ : Productive E n t n t) h
  · intro i hi
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro u a v he
      simpa [encodeSnapshot] using ht.source i hi u a v (by simpa [encodeTemplate] using he)
    · intro u hu
      obtain ⟨p,hp,hP⟩ := ht.productive i hi.le u (by simpa [encodeSnapshot] using hu)
      cases p with
      | nil => simp at hp; omega
      | cons a p =>
        obtain ⟨a,v⟩ := a
        exact ⟨a,v,by simpa [encodeTemplate] using hP.1⟩
    · intro x
      simp only [encodeSnapshot, encodeTemplate, Finset.mem_filter, Finset.mem_univ, true_and]
      exact reachable_update.trans ⟨fun ⟨u,a,_,he⟩ => ⟨u,a,he⟩,
        fun ⟨u,a,he⟩ => ⟨u,a,ht.source i hi u a x he,he⟩⟩
    · intro x y
      simp only [encodeSnapshot, encodeTemplate, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [guard_update hr]
      constructor
      · rintro ⟨u,v,a,b,_,h₁,h₂,hab,hc⟩
        exact ⟨u,v,a,b,h₁,h₂,hab,hc⟩
      · rintro ⟨u,v,a,b,h₁,h₂,hab,hc⟩
        exact ⟨u,v,a,b,ht.source i hi u a x h₁,h₁,h₂,hab,hc⟩
    · intro x
      simp only [encodeSnapshot, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hg
      have hh := hg
      obtain ⟨p,_,hp,_,hP,_,_,_⟩ := hh
      exact guard_no_loop C hr (ht.productive (i+1) (by omega) x ⟨p,hp,hP⟩) hg

#print axioms code_encodes_run

end Width.GuardGrowth
