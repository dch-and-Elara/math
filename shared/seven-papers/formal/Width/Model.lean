import Mathlib.Data.List.Forall2
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

namespace Width

variable {A S : Type*}

/-- At time i the edge (s,a,t) reads a and goes from s to t. -/
abbrev Edges (A S : Type*) := ℕ → S → A → S → Prop

abbrev Path (A S : Type*) := List (A × S)

def word (p : Path A S) : List A := p.map Prod.fst

/-- The targets in the list distinguish paths even when their words agree. -/
def Walk (E : Edges A S) : ℕ → S → Path A S → S → Prop
  | _, s, [], t => s = t
  | i, s, (a, u) :: p, t => E i s a u ∧ Walk E (i + 1) u p t

theorem walk_append {E : Edges A S} {p q : Path A S} {i : ℕ} {s u t : S}
    (hp : Walk E i s p u) (hq : Walk E (i + p.length) u q t) :
    Walk E i s (p ++ q) t := by
  induction p generalizing i s with
  | nil =>
    change s = u at hp
    subst s
    simpa using hq
  | cons a p ih =>
    rcases a with ⟨a, v⟩
    change E i s a v ∧ Walk E (i+1) v p u at hp
    change E i s a v ∧ Walk E (i+1) v (p ++ q) t
    refine ⟨hp.1, ih hp.2 ?_⟩
    simpa only [List.length_cons, show i + (p.length + 1) = i + 1 + p.length by omega] using hq

def Confusable (r : A → A → Prop) (p q : Path A S) : Prop :=
  List.Forall₂ r (word p) (word q)

theorem confusable_append {r : A → A → Prop} {p q v w : Path A S}
    (h₁ : Confusable r p q) (h₂ : Confusable r v w) :
    Confusable r (p ++ v) (q ++ w) := by
  simpa [Confusable, word] using List.rel_append h₁ h₂

theorem confusable_self {r : A → A → Prop} (hr : ∀ a, r a a) (p : Path A S) :
    Confusable r p p := by
  induction p with
  | nil => exact List.Forall₂.nil
  | cons a p ih => exact List.Forall₂.cons (hr a.1) ih

/-- Independence of the accepted language and unambiguity are separate fields.
    The accepted language is the image under word of the successful paths. -/
structure Code (r : A → A → Prop) (E : Edges A S) (n : ℕ) (s t : S) : Prop where
  unambiguous : ∀ {p q : Path A S}, p.length = n → q.length = n →
    Walk E 0 s p t → Walk E 0 s q t → word p = word q → p = q
  independent : ∀ {p q : Path A S}, p.length = n → q.length = n →
    Walk E 0 s p t → Walk E 0 s q t → Confusable r p q → word p = word q

theorem Code.eq_of_confusable {r : A → A → Prop} {E : Edges A S}
    {n : ℕ} {s t : S} (C : Code r E n s t) {p q : Path A S}
    (hp : p.length = n) (hq : q.length = n) (hP : Walk E 0 s p t)
    (hQ : Walk E 0 s q t) (h : Confusable r p q) : p = q :=
  C.unambiguous hp hq hP hQ (C.independent hp hq hP hQ h)

/-- Splicing a common suffix rules out two distinct confusable prefixes
    at the same productive state. -/
theorem prefix_eq_of_confusable {r : A → A → Prop} {E : Edges A S}
    {n : ℕ} {s t u : S} (C : Code r E n s t) (hr : ∀ a, r a a)
    {p q f : Path A S} {i : ℕ} (hp : p.length = i) (hq : q.length = i)
    (hf : i + f.length = n) (hP : Walk E 0 s p u) (hQ : Walk E 0 s q u)
    (hF : Walk E i u f t) (h : Confusable r p q) : p = q := by
  have hPF : Walk E 0 s (p ++ f) t := walk_append hP (by simpa [hp] using hF)
  have hQF : Walk E 0 s (q ++ f) t := walk_append hQ (by simpa [hq] using hF)
  have hEq := C.eq_of_confusable (by simpa [hp] using hf) (by simpa [hq] using hf)
    hPF hQF (confusable_append h (confusable_self hr f))
  exact (List.append_left_inj f).mp hEq

end Width


namespace Width

variable {A S : Type*} {E : Edges A S}

theorem walk_end_unique {p : Path A S} {i : ℕ} {s u v : S}
    (hu : Walk E i s p u) (hv : Walk E i s p v) : u = v := by
  induction p generalizing i s with
  | nil => exact hu.symm.trans hv
  | cons a p ih =>
    rcases a with ⟨a, w⟩
    exact ih hu.2 hv.2

theorem walk_split {p q : Path A S} {i : ℕ} {s t : S}
    (h : Walk E i s (p ++ q) t) :
    ∃ u, Walk E i s p u ∧ Walk E (i + p.length) u q t := by
  induction p generalizing i s with
  | nil => exact ⟨s, rfl, by simpa using h⟩
  | cons a p ih =>
    rcases a with ⟨a, w⟩
    obtain ⟨u, hp, hq⟩ := ih h.2
    refine ⟨u, ⟨h.1, hp⟩, ?_⟩
    simpa only [List.length_cons, show i + (p.length + 1) = i + 1 + p.length by omega] using hq

/-- No two paths across a block between reachable and productive endpoints
    can spell the same word. Only unambiguity is needed for this bound. -/
theorem block_word_injective {r : A → A → Prop} {n i m : ℕ} {s t u v : S}
    (C : Code r E n s t) {a b : Path A S}
    (ha : a.length = i) (hb : i + m + b.length = n)
    (hA : Walk E 0 s a u) (hB : Walk E (i+m) v b t)
    {p q : Path A S} (hp : p.length = m) (hq : q.length = m)
    (hP : Walk E i u p v) (hQ : Walk E i u q v)
    (hw : word p = word q) : p = q := by
  have hAP : Walk E 0 s (a ++ p) v := walk_append hA (by simpa [ha] using hP)
  have hAQ : Walk E 0 s (a ++ q) v := walk_append hA (by simpa [ha] using hQ)
  have hAPB := walk_append hAP (q := b) (t := t) (by simpa [ha, hp] using hB)
  have hAQB := walk_append hAQ (q := b) (t := t) (by simpa [ha, hq] using hB)
  have heq := C.unambiguous (by simpa [ha, hp, Nat.add_assoc] using hb) (by simpa [ha, hq, Nat.add_assoc] using hb)
    hAPB hAQB (by simp [word, List.map_append, show p.map Prod.fst = q.map Prod.fst from hw])
  exact (List.append_right_inj a).mp ((List.append_left_inj b).mp (by simpa [List.append_assoc] using heq))

end Width


