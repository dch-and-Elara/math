import GuardGrowth.GuardUpdate

namespace Width.GuardGrowth

open scoped Classical

variable {A S : Type*}

abbrev Snapshot (S : Type*) := Finset S × Finset (S × S)
abbrev Template (A S : Type*) := Finset (S × A × S)

abbrev initial (s : S) : Snapshot S := ({s}, ∅)

def templateEdges (e : ℕ → Template A S) : Edges A S :=
  fun i u a v => (u,a,v) ∈ e i

/-- A finite edge of the guard automaton. The first two fields give both
source validity and productivity through the template. -/
structure Step (r : A → A → Prop) (g h : Snapshot S) (e : Template A S) : Prop where
  input : ∀ {u a v}, (u,a,v) ∈ e → u ∈ g.1
  nondead : ∀ u ∈ g.1, ∃ a v, (u,a,v) ∈ e
  targets : ∀ x, x ∈ h.1 ↔ ∃ u a, (u,a,x) ∈ e
  conflicts : ∀ x y, (x,y) ∈ h.2 ↔ ∃ u v a b, (u,a,x) ∈ e ∧ (v,b,y) ∈ e ∧ r a b ∧
    ((u,v) ∈ g.2 ∨ (u = v ∧ (a,x) ≠ (b,y)))
  loopless : ∀ x, (x,x) ∉ h.2

theorem Step.target_mem {r : A → A → Prop} {g h : Snapshot S} {e : Template A S}
    (H : Step r g h e) {u a v} (he : (u,a,v) ∈ e) : v ∈ h.1 :=
  (H.targets v).mpr ⟨u,a,he⟩

structure Run (r : A → A → Prop) (s t : S) (n : ℕ)
    (g : ℕ → Snapshot S) (e : ℕ → Template A S) : Prop where
  start : g 0 = initial s
  finish : g n = initial t
  step : ∀ i < n, Step r (g i) (g (i+1)) (e i)

theorem Run.reachable {r : A → A → Prop} {s t : S} {n : ℕ} {g : ℕ → Snapshot S} {e}
    (R : Run r s t n g e) {i : ℕ} (hi : i ≤ n) (u : S) :
    Reachable (templateEdges e) s i u ↔ u ∈ (g i).1 := by
  induction i generalizing u with
  | zero =>
    rw [R.start]
    change Reachable (templateEdges e) s 0 u ↔ u ∈ ({s} : Finset S)
    rw [Finset.mem_singleton]
    constructor
    · rintro ⟨p,hp,hP⟩
      rw [List.length_eq_zero_iff] at hp
      subst p
      exact hP.symm
    · rintro rfl
      exact ⟨[],rfl,rfl⟩
  | succ i ih =>
    have H := R.step i (by omega)
    rw [reachable_update, H.targets]
    constructor
    · rintro ⟨v,a,_,he⟩
      exact ⟨v,a,he⟩
    · rintro ⟨v,a,he⟩
      exact ⟨v,a,(ih (by omega) v).mpr (H.input he),he⟩

theorem Run.conflict_exact {r : A → A → Prop} {s t : S} {n : ℕ} {g : ℕ → Snapshot S} {e}
    (R : Run r s t n g e) (hr : ∀ a, r a a) {i : ℕ} (hi : i ≤ n) (u v : S) :
    Guard r (templateEdges e) s i u v ↔ (u,v) ∈ (g i).2 := by
  induction i generalizing u v with
  | zero =>
    rw [R.start]
    change Guard r (templateEdges e) s 0 u v ↔ (u,v) ∈ (∅ : Finset (S × S))
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨p,q,hp,hq,_,_,hne,_⟩
    simp only [List.length_eq_zero_iff] at hp hq
    exact hne (hp.trans hq.symm)
  | succ i ih =>
    have H := R.step i (by omega)
    rw [guard_update hr, H.conflicts]
    constructor
    · rintro ⟨x,y,a,b,_,h₁,h₂,hab,hconf⟩
      exact ⟨x,y,a,b,h₁,h₂,hab,hconf.imp_left ((ih (by omega) x y).mp)⟩
    · rintro ⟨x,y,a,b,h₁,h₂,hab,hconf⟩
      exact ⟨x,y,a,b,(R.reachable (by omega) x).mpr (H.input h₁),h₁,h₂,hab,
        hconf.imp_left ((ih (by omega) x y).mpr)⟩

theorem Run.productive {r : A → A → Prop} {s t : S} {n : ℕ} {g : ℕ → Snapshot S} {e}
    (R : Run r s t n g e) {i : ℕ} (hi : i ≤ n) {u : S} (hu : u ∈ (g i).1) :
    Productive (templateEdges e) n t i u := by
  have hp (d : ℕ) : ∀ i u, i + d = n → u ∈ (g i).1 → Productive (templateEdges e) n t i u := by
    induction d with
    | zero =>
      intro i u he hu
      simp only [Nat.add_zero] at he
      subst i
      rw [R.finish] at hu
      exact ⟨[],by simp,Finset.mem_singleton.mp hu⟩
    | succ d ih =>
      intro i u he hu
      have H := R.step i (by omega)
      obtain ⟨a,v,hev⟩ := H.nondead u hu
      obtain ⟨p,hp,hP⟩ := ih (i+1) v (by omega) (H.target_mem hev)
      exact ⟨(a,v)::p, by simp only [List.length_cons]; omega, hev,hP⟩
  exact hp (n-i) i u (Nat.add_sub_of_le hi) hu

theorem Run.code {r : A → A → Prop} {s t : S} {n : ℕ} {g : ℕ → Snapshot S} {e}
    (R : Run r s t n g e) (hr : ∀ a, r a a) : Code r (templateEdges e) n s t := by
  apply code_of_no_final_conflict hr
  intro hc
  have he := (R.conflict_exact hr le_rfl t t).mp hc
  rw [R.finish] at he
  exact Finset.notMem_empty _ he

/-- For each layer the chosen state set consists exactly of the active states
of the actual trimmed code. -/
theorem Run.active {r : A → A → Prop} {s t : S} {n : ℕ} {g : ℕ → Snapshot S} {e}
    (R : Run r s t n g e) {i : ℕ} (hi : i ≤ n) (u : S) :
    (Reachable (templateEdges e) s i u ∧ Productive (templateEdges e) n t i u) ↔ u ∈ (g i).1 :=
  ⟨fun h => (R.reachable hi u).mp h.1,
    fun h => ⟨(R.reachable hi u).mpr h, R.productive hi h⟩⟩

#print axioms guard_update
#print axioms Run.code
#print axioms Run.active

end Width.GuardGrowth
