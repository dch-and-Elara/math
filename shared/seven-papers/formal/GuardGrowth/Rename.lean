import GuardGrowth.GrowthCounts
import Width.Nondeterministic

namespace Width.GuardGrowth

open scoped Classical

variable {A S T : Type*} {E : Edges A S} {n : ℕ} {s t : S} {r : A → A → Prop}

/-- Extend the layerwise injections arbitrarily outside the active cuts. -/
structure Naming (E : Edges A S) (n : ℕ) (s t : S) (z : T) where
  name : ℕ → S → T
  start : name 0 s = z
  finish : name n t = z
  inj : ∀ i, ∀ u v, Active E n s t i u → Active E n s t i v → name i u = name i v → u = v

theorem exists_naming [Fintype S] [Fintype T] (z : T)
    (h : ∀ i ≤ n, Fintype.card (CutState E n s t i) ≤ Fintype.card T) :
    Nonempty (Naming E n s t z) := by
  have he (i : ℕ) (hi : i ≤ n) : Nonempty (CutState E n s t i ↪ T) :=
    Function.Embedding.nonempty_of_card_le (h i hi)
  let f (i : ℕ) (u : S) : T := if hi : 0 < i ∧ i < n then
      if hu : Active E n s t i u then (Classical.choice (he i hi.2.le)) ⟨u,hu⟩ else z
    else z
  refine ⟨⟨f,by simp [f],by simp [f],?_⟩⟩
  intro i u v hu hv heq
  by_cases h₀ : i = 0
  · subst i
    obtain ⟨p,hp,hP⟩ := hu.1
    obtain ⟨q,hq,hQ⟩ := hv.1
    rw [List.length_eq_zero_iff] at hp hq
    subst p q
    exact hP.symm.trans hQ
  by_cases hn : i < n
  · simp only [f,dite_eq_left (show 0 < i ∧ i < n from ⟨Nat.pos_of_ne_zero h₀,hn⟩),
      dite_eq_left hu,dite_eq_left hv] at heq
    exact congrArg Subtype.val ((Classical.choice (he i hn.le)).injective heq)
  · obtain ⟨p,hp,hP⟩ := hu.2
    obtain ⟨q,hq,hQ⟩ := hv.2
    have ep := List.length_eq_zero_iff.mp (show p.length = 0 by omega)
    have eq := List.length_eq_zero_iff.mp (show q.length = 0 by omega)
    subst p q
    exact hP.trans hQ.symm

namespace Naming

variable {z : T} (F : Naming E n s t z)

def edges : Edges A T := fun i x a y =>
  ∃ u v, Active E n s t i u ∧ Active E n s t (i+1) v ∧ E i u a v ∧
    F.name i u = x ∧ F.name (i+1) v = y

def rename : ℕ → Path A S → Path A T
  | _, [] => []
  | i, (a,u)::p => (a,F.name (i+1) u)::rename (i+1) p

theorem word_rename (i : ℕ) (p : Path A S) : word (F.rename i p) = word p := by
  induction p generalizing i with
  | nil => rfl
  | cons x p ih =>
    obtain ⟨a,u⟩ := x
    exact congrArg (List.cons a) (ih (i+1))

theorem length_rename (i : ℕ) (p : Path A S) : (F.rename i p).length = p.length := by
  rw [← word_length,F.word_rename,word_length]

theorem forward {i u} {p : Path A S} (hu : Reachable E s i u)
    (hp : i + p.length = n) (hP : Walk E i u p t) :
    Walk F.edges i (F.name i u) (F.rename i p) z := by
  induction p generalizing i u with
  | nil =>
    change u = t at hP
    subst u
    have hi : i = n := by simpa using hp
    subst i
    exact F.finish
  | cons x p ih =>
    obtain ⟨a,v⟩ := x
    have hv : Reachable E s (i+1) v := reachable_update.mpr ⟨u,a,hu,hP.1⟩
    have hlen : i+1+p.length = n := by simp only [List.length_cons] at hp; omega
    exact ⟨⟨u,v,⟨hu,_,hp,hP⟩,⟨hv,p,hlen,hP.2⟩,hP.1,rfl,rfl⟩,ih hv hlen hP.2⟩

theorem backward {i u} {q : Path A T} (hu : Active E n s t i u)
    (hq : i + q.length = n) (hQ : Walk F.edges i (F.name i u) q z) :
    ∃ p, Walk E i u p t ∧ F.rename i p = q := by
  induction q generalizing i u with
  | nil =>
    obtain ⟨p,hp,hP⟩ := hu.2
    rw [List.length_nil] at hq
    have ep := List.length_eq_zero_iff.mp (show p.length = 0 by omega)
    subst p
    exact ⟨[],hP,rfl⟩
  | cons x q ih =>
    obtain ⟨a,y⟩ := x
    obtain ⟨w,v,hw,hv,he,hx,hy⟩ := hQ.1
    have heq := F.inj i w u hw hu hx
    subst w y
    obtain ⟨p,hP,hpq⟩ := ih hv (by simp only [List.length_cons] at hq; omega) hQ.2
    exact ⟨(a,v)::p,⟨he,hP⟩,by rw [rename,hpq]⟩

theorem reach (hs : Productive E n t 0 s) (i : ℕ) (x : T) :
    Reachable F.edges z i x ↔ ∃ u, Active E n s t i u ∧ F.name i u = x
    := by
  induction i generalizing x with
  | zero =>
    constructor
    · rintro ⟨p,hp,hP⟩
      rw [List.length_eq_zero_iff] at hp
      subst p
      exact ⟨s,⟨⟨[],rfl,rfl⟩,hs⟩,F.start.trans hP⟩
    · rintro ⟨u,⟨⟨p,hp,hP⟩,_⟩,rfl⟩
      rw [List.length_eq_zero_iff] at hp
      subst p
      change s = u at hP
      subst u
      exact ⟨[],rfl,F.start.symm⟩
  | succ i ih =>
    rw [reachable_update]
    constructor
    · rintro ⟨y,a,_,u,v,_,hv,_,_,he⟩
      exact ⟨v,hv,he⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨u,a,hu,he⟩ := reachable_update.mp hv.1
      obtain ⟨p,hp,hP⟩ := hv.2
      have hu' : Active E n s t i u := ⟨hu,(a,v)::p,by simp only [List.length_cons]; omega,he,hP⟩
      exact ⟨F.name i u,a,(ih _).mpr ⟨u,hu',rfl⟩,u,v,hu',hv,he,rfl,rfl⟩

theorem trimmed (hs : Productive E n t 0 s) : Trimmed F.edges z z n := by
  constructor
  · intro i _ x hx
    obtain ⟨u,hu,rfl⟩ := (F.reach hs i x).mp hx
    obtain ⟨p,hp,hP⟩ := hu.2
    exact ⟨F.rename i p,by rw [F.length_rename,hp],F.forward hu.1 hp hP⟩
  · rintro i _ x a y ⟨u,v,hu,_,_,hx,_⟩
    exact (F.reach hs i x).mpr ⟨u,hu,hx⟩

theorem code (hs : Productive E n t 0 s) (hr : ∀ a, r a a) (C : Code r E n s t) :
    Code r F.edges n z z := by
  apply code_of_no_final_conflict hr
  rintro ⟨p,q,hp,hq,hP,hQ,hne,hconf⟩
  have h₀ : Active E n s t 0 s := ⟨⟨[],rfl,rfl⟩,hs⟩
  obtain ⟨p',hP',rfl⟩ := F.backward h₀ (q := p) (by omega) (by rw [F.start]; exact hP)
  obtain ⟨q',hQ',rfl⟩ := F.backward h₀ (q := q) (by omega) (by rw [F.start]; exact hQ)
  rw [F.length_rename] at hp hq
  rw [Confusable,F.word_rename,F.word_rename] at hconf
  exact hne (congrArg (F.rename 0) (C.eq_of_confusable hp hq hP' hQ' hconf))

theorem reads (hs : Productive E n t 0 s) (w : List A) (hw : w.length = n) :
    Reads F.edges 0 z w z ↔ Reads E 0 s w t := by
  rw [reads_iff_walk,reads_iff_walk]
  constructor
  · rintro ⟨q,hq,hQ⟩
    have h₀ : Active E n s t 0 s := ⟨⟨[],rfl,rfl⟩,hs⟩
    obtain ⟨p,hP,rfl⟩ := F.backward h₀ (q := q) (by rw [← word_length,hq,hw,zero_add])
      (by rw [F.start]; exact hQ)
    exact ⟨p,(F.word_rename _ _).symm.trans hq,hP⟩
  · rintro ⟨p,hp,hP⟩
    have h := F.forward (i := 0) (u := s) ⟨[],rfl,rfl⟩
      (p := p) (by rw [← word_length,hp,hw,zero_add]) hP
    rw [F.start] at h
    exact ⟨_,(F.word_rename 0 p).trans hp,h⟩

theorem card [Fintype A] (hs : Productive E n t 0 s) :
    Fintype.card (AcceptedWord F.edges n z z) = Fintype.card (AcceptedWord E n s t) := by
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro w
  exact (reads_ofFn_iff_segment w).symm.trans
    ((F.reads hs _ List.length_ofFn).trans (reads_ofFn_iff_segment w))

end Naming

theorem codeScore_of_width [Fintype A] [Fintype S] [Fintype T] (z : T)
    (C : Code r E n s t) (hr : ∀ a, r a a) [Nonempty (AcceptedWord E n s t)]
    (h : ∀ i ≤ n, Fintype.card (CutState E n s t i) ≤ Fintype.card T) :
    Fintype.card (AcceptedWord E n s t) ∈ codeScores r z n := by
  obtain ⟨F⟩ := exists_naming z h
  obtain ⟨⟨w,p,_⟩⟩ := (inferInstance : Nonempty (AcceptedWord E n s t))
  have hs : Productive E n t 0 s := ⟨List.ofFn p.val,by simp,p.property⟩
  exact ⟨F.edges,F.trimmed hs,F.code hs hr C,(F.card hs).symm⟩

#print axioms codeScore_of_width

end Width.GuardGrowth
