import Network.FormatGeometry

namespace Network

open Set

/-- Closure operations for sets and maps in one common language. Only
    coordinate projections, finite tuples, composition and finite Boolean
    operations are used to assemble the DAG relation. -/
structure FormatDefinability where
  Map : {X Y : Type} → (X → Y) → Prop
  Rel : {X : Type} → Set X → Prop
  fst : ∀ {X Y : Type}, Map (Prod.fst : X × Y → X)
  snd : ∀ {X Y : Type}, Map (Prod.snd : X × Y → Y)
  eval : ∀ {ι : Type} [Finite ι] {Y : ι → Type} (i : ι), Map (Function.eval i : (∀ i, Y i) → Y i)
  comp : ∀ {X Y Z : Type} {f : X → Y} {g : Y → Z}, Map f → Map g → Map (g ∘ f)
  pair : ∀ {X Y Z : Type} {f : X → Y} {g : X → Z}, Map f → Map g → Map (fun x => (f x,g x))
  tuple : ∀ {X ι : Type} [Finite ι] {Y : ι → Type} {f : (i : ι) → X → Y i},
    (∀ i, Map (f i)) → Map (fun x i => f i x)
  equal : ∀ {X Y : Type} {f g : X → Y}, Map f → Map g → Rel {x | f x = g x}
  univ : ∀ {X : Type}, Rel (univ : Set X)
  all : ∀ {X ι : Type} [Finite ι] (A : ι → Set X), (∀ i, Rel (A i)) → Rel (⋂ i, A i)

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}
  (L : SourceLayout G)

noncomputable def formatGraphRun (f : Analog G d b)
    (z : (i : Fin s) → FormatGraphSpace (d := d) (b := b) G L i) (v : Fin n) :
    Block (outputDim G d b v) :=
  if h : L.origin v = none then
    f v (fun i => (z i).1, fun w => formatGraphRun f z w)
  else
    let j := Option.ne_none_iff_exists'.mp h
    (z j.choose).2 ⟨v, j.choose_spec⟩
termination_by v.val
decreasing_by exact G.earlier v w w.property

theorem formatGraphRun_eq (f : Analog G d b)
    (z : (i : Fin s) → FormatGraphSpace (d := d) (b := b) G L i) (v : Fin n) :
    run G (fun w p => if hw : L.origin w = none then f w p else
      let o := Option.ne_none_iff_exists'.mp hw
      (z o.choose).2 ⟨w, o.choose_spec⟩) (fun i => (z i).1) v = formatGraphRun G L f z v := by
  apply run_unique
  intro w
  rw [formatGraphRun]
  rfl

theorem format_graph_run_definable (D : FormatDefinability) (f : Analog G d b)
    (hf : ∀ v, L.origin v = none → D.Map (f v)) (v : Fin n) :
    D.Map (fun z => formatGraphRun G L f z v) := by
  by_cases h : L.origin v = none
  · have hr (z : (i : Fin s) → FormatGraphSpace (d := d) (b := b) G L i) :
        formatGraphRun G L f z v = f v (fun i => (z i).1, fun w => formatGraphRun G L f z w) := by
      rw [formatGraphRun, dite_eq_left h]
    simp only [hr]
    exact D.comp (D.pair (D.tuple fun i : G.raw v => D.comp (D.eval i.val) D.fst)
      (D.tuple fun w : G.incoming v => format_graph_run_definable D f hf w.val)) (hf v h)
  · let j := Option.ne_none_iff_exists'.mp h
    have hr (z : (i : Fin s) → FormatGraphSpace (d := d) (b := b) G L i) :
        formatGraphRun G L f z v = (z j.choose).2 ⟨v,j.choose_spec⟩ := by
      rw [formatGraphRun, dite_eq_right h]
    simp only [hr]
    exact D.comp (D.comp (D.eval j.choose) D.snd) (D.eval (⟨v,j.choose_spec⟩ : Slots G L j.choose))
termination_by v.val
decreasing_by exact G.earlier v w w.property

theorem format_relation_definable (D : FormatDefinability) (f : Analog G d b)
    (hf : ∀ v, L.origin v = none → D.Map (f v)) : D.Rel (formatRelation G L f) := by
  let A (v : Fin n) : Set ((i : Fin s) → FormatGraphSpace (d := d) (b := b) G L i) :=
    {z | ∀ i (h : G.demand v = some i), formatGraphRun G L f z v = wanted G h (fun j => (z j).1)}
  have hA (v : Fin n) : D.Rel (A v) := by
    cases he : G.demand v with
    | none =>
      have h : A v = univ := by ext z; simp [A,he]
      rw [h]
      exact D.univ
    | some i =>
      have h : A v = {z | formatGraphRun G L f z v = wanted G he (fun j => (z j).1)} := by
        ext z
        refine ⟨fun hx => hx i he, ?_⟩
        intro hx j hj
        have hij := Option.some.inj (he.symm.trans hj)
        subst j
        exact hx
      rw [h]
      apply D.equal (format_graph_run_definable G L D f hf v)
      exact D.tuple fun k => D.comp (D.comp (D.eval i) D.fst)
        (D.eval (Fin.cast (by simp [outputDim,he]) k : Fin (d i)))
  have h : formatRelation G L f = ⋂ v, A v := by
    ext z
    simp only [formatRelation, A, mem_iInter, mem_ofPred_eq, formatGraphRun_eq]
  rw [h]
  exact D.all A hA

#print axioms Network.format_relation_definable

end Network
