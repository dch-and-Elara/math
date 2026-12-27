import Network.LanguageFloor
import Network.LanguagePolynomial
namespace Network.Language
open Set
noncomputable section

/-- Extra relation symbols, indexed by arity. Functions can be added by
including their graphs. With no extra symbols this is the ordered field. -/
abbrev Signature := (k : ℕ) → Set (Block k) → Prop
def orderedField : Signature := fun _ _ => False

inductive Coord : {X : Type} → (X → ℝ) → Prop where
  | scalar : Coord (id : ℝ → ℝ)
  | fst {X Y : Type} {x : X → ℝ} : Coord x → Coord (fun z : X × Y => x z.1)
  | snd {X Y : Type} {y : Y → ℝ} : Coord y → Coord (fun z : X × Y => y z.2)
  | slot {ι : Type} [Finite ι] {X : ι → Type} (i : ι) {x : X i → ℝ} :
      Coord x → Coord (fun z : ∀ i, X i => x (z i))

inductive Term {X : Type} : (X → ℝ) → Prop where
  | read {x : X → ℝ} : Coord x → Term x
  | const (r : ℝ) : Term (fun _ => r)
  | add {u v : X → ℝ} : Term u → Term v → Term (fun z => u z + v z)
  | mul {u v : X → ℝ} : Term u → Term v → Term (fun z => u z * v z)

/-- First-order formulas with real coefficients and one scalar per
quantifier. No bound is imposed on the finite number of quantifiers. -/
inductive Formula (S : Signature) : {X : Type} → Set X → Prop where
  | eq {X : Type} {u v : X → ℝ} : Term u → Term v → Formula S {z | u z = v z}
  | lt {X : Type} {u v : X → ℝ} : Term u → Term v → Formula S {z | u z < v z}
  | atom {X : Type} {k : ℕ} {P : Set (Block k)} {u : Fin k → X → ℝ} :
      S k P → (∀ i, Term (u i)) → Formula S {z | (fun i => u i z) ∈ P}
  | neg {X : Type} {A : Set X} : Formula S A → Formula S Aᶜ
  | conj {X : Type} {A B : Set X} : Formula S A → Formula S B → Formula S (A ∩ B)
  | ex {X : Type} {A : Set (X × ℝ)} : Formula S A → Formula S {x | ∃ r, (x,r) ∈ A}

/-- Interpretation rules for definability in the same structure. -/
structure Interprets (S : Signature) (D : FormatDefinability) : Prop where
  scalar : D.Map (id : ℝ → ℝ)
  const : ∀ {X : Type} (r : ℝ), D.Map (fun _ : X => r)
  add : D.Map (fun p : ℝ × ℝ => p.1+p.2)
  mul : D.Map (fun p : ℝ × ℝ => p.1*p.2)
  lt : D.Rel {p : ℝ × ℝ | p.1 < p.2}
  symbol : ∀ {k} {P : Set (Block k)}, S k P → D.Rel P
  pull : ∀ {X Y : Type} {f : X → Y} {A}, D.Map f → D.Rel A → D.Rel (f ⁻¹' A)
  neg : ∀ {X : Type} {A : Set X}, D.Rel A → D.Rel Aᶜ
  conj : ∀ {X : Type} {A B : Set X}, D.Rel A → D.Rel B → D.Rel (A ∩ B)
  ex : ∀ {X : Type} {A : Set (X × ℝ)}, D.Rel A → D.Rel {x | ∃ r, (x,r) ∈ A}
  graph : ∀ {X Y : Type} {f : X → Y}, D.Rel {p : X × Y | f p.1 = p.2} → D.Map f

variable {S : Signature} {D : FormatDefinability} (M : Interprets S D)
include M

theorem coord_map {X : Type} {x : X → ℝ} (h : Coord x) : D.Map x := by
  induction h with
  | scalar => exact M.scalar
  | fst _ ih => exact D.comp D.fst ih
  | snd _ ih => exact D.comp D.snd ih
  | slot i _ ih => exact D.comp (D.eval i) ih

theorem term_map {X : Type} {u : X → ℝ} (h : Term u) : D.Map u := by
  induction h with
  | read e => exact coord_map M e
  | const r => exact M.const r
  | add _ _ a b => exact D.comp (g := fun p : ℝ × ℝ => p.1+p.2) (D.pair a b) M.add
  | mul _ _ a b => exact D.comp (g := fun p : ℝ × ℝ => p.1*p.2) (D.pair a b) M.mul

theorem interpret {X : Type} {A : Set X} (h : Formula S A) : D.Rel A := by
  induction h with
  | eq a b => exact D.equal (term_map M a) (term_map M b)
  | lt a b => exact M.pull (D.pair (term_map M a) (term_map M b)) M.lt
  | atom a b => exact M.pull (D.tuple fun i => term_map M (b i)) (M.symbol a)
  | neg _ ih => exact M.neg ih
  | conj _ _ a b => exact M.conj a b
  | ex _ ih => exact M.ex ih

variable {s n m : ℕ} {G : Topology s n} {L : SourceLayout G}
  {d : Fin s → ℕ} {b : Fin n → ℕ}

def Program (S : Signature) (L : SourceLayout G) (f : Block m → Analog G d b) : Prop :=
  ∀ v, L.origin v = none →
    Formula S {p : (Block m × Port G d b v) × Block (outputDim G d b v) |
      f p.1.1 v p.1.2 = p.2}

theorem fixed {f : Block m → Analog G d b} (h : Program S L f) : Fixed G L D f :=
  fun v hv => M.graph (interpret M (h v hv))

end
#print axioms interpret
#print axioms fixed
end Network.Language
