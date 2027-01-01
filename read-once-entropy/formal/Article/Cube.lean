import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-! A Walsh cube is built from the fair bit by Cartesian products.
The same product indexes masks and assignments. The Read syntax below
only uses these particular bases, and its two children have disjoint bits. -/
namespace ReadOnce
noncomputable section
set_option maxHeartbeats 850000

structure Cube where
  X : Type
  finite : Fintype X
  eq : DecidableEq X
  empty : X
  I : Type
  coords : Fintype I
  fix : I → Bool → X → X
  char : X → X → ℝ
  constant : ∀ x,char empty x = 1
  symmetric : ∀ x y,char x y = char y x
  orth : ∀ x y, ∑ s, char s x * char s y = if x=y then (Fintype.card X:ℝ) else 0

attribute [instance] Cube.finite Cube.coords Cube.eq

namespace Cube
variable (A B : Cube)
instance : Nonempty A.X := ⟨A.empty⟩

def bit : Cube where
  X := Bool
  finite := inferInstance
  eq := inferInstance
  empty := false
  I := Unit
  coords := inferInstance
  fix _ b _ := b
  char s x := if s && x then -1 else 1
  constant x := by simp
  symmetric := by intro x y;cases x <;> cases y <;> rfl
  orth x y := by cases x <;> cases y <;> norm_num [Fintype.sum_bool]

def single : Cube where
  X := Unit
  finite := inferInstance
  eq := inferInstance
  empty := ()
  I := Empty
  coords := inferInstance
  fix i := i.elim
  char _ _ := 1
  constant _ := rfl
  symmetric _ _ := rfl
  orth x y := by simp

def prod : Cube where
  X := A.X × B.X
  finite := inferInstance
  eq := inferInstance
  empty := (A.empty,B.empty)
  I := A.I ⊕ B.I
  coords := inferInstance
  fix k b x := match k with
    | .inl i => (A.fix i b x.1,x.2)
    | .inr i => (x.1,B.fix i b x.2)
  char s x := A.char s.1 x.1 * B.char s.2 x.2
  constant x := by simp [A.constant,B.constant]
  symmetric x y := by rw [A.symmetric _ y.1,B.symmetric _ y.2]
  orth x y := by
    rw [Fintype.sum_prod_type]
    have eq : (∑ i, ∑ j, A.char i x.1 * B.char j x.2 * (A.char i y.1 * B.char j y.2)) =
        (∑ i, A.char i x.1 * A.char i y.1) * (∑ j, B.char j x.2 * B.char j y.2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    dsimp only
    rw [eq,A.orth,B.orth,Fintype.card_prod,Nat.cast_mul]
    by_cases e : x.1 = y.1 <;> by_cases f : x.2 = y.2 <;> simp [Prod.ext_iff,e,f]

def vol : ℝ := Fintype.card A.X
theorem vol_pos : 0 < A.vol := by unfold vol;positivity
theorem vol_prod : (A.prod B).vol = A.vol * B.vol := by
  change (Fintype.card (A.X × B.X):ℝ) = _
  rw [Fintype.card_prod,Nat.cast_mul];rfl

end Cube

variable {A B : Cube}
abbrev Func (A : Cube) := A.X → ℝ

def neg (f : Func A) : Func A := fun x => 1-f x
def tensor (f : Func A) (g : Func B) : Func (A.prod B) := fun x => f x.1 * g x.2
def either (f : Func A) (g : Func B) := neg (tensor (neg f) (neg g))
def bitVal : Func Cube.bit := (fun x : Bool => if x then (1:ℝ) else 0)

/-- Binary AND, NOT and independent leaves. OR is defined by De Morgan.
Leaf constants allow the redundant coordinate created by a restriction. -/
inductive Read : {A : Cube} → Func A → Prop
  | leaf : Read bitVal
  | zeroBit : Read (A:=Cube.bit) (fun _ => 0)
  | zero : Read (A:=Cube.single) (fun _ => 0)
  | flip {A : Cube} {f : Func A} (h : Read f) : Read (neg f)
  | both {A B : Cube} {f : Func A} {g : Func B} (h : Read f) (j : Read g) : Read (tensor f g)

theorem Read.either {f : Func A} {g : Func B} (h : Read f) (j : Read g) :
    Read (ReadOnce.either f g) := (h.flip.both j.flip).flip

def restrict (f : Func A) (i : A.I) (b : Bool) : Func A := fun x => f (A.fix i b x)

theorem Read.fixed {f : Func A} (h : Read f) (i : A.I) (b : Bool) :
    Read (restrict f i b) := by
  induction h with
  | zero => exact Read.zero
  | zeroBit => exact Read.zeroBit
  | leaf =>
    cases b
    · exact Read.zeroBit
    · change Read (A:=Cube.bit) (fun _ => 1)
      convert Read.zeroBit.flip using 1
      funext x; simp [neg]
  | flip _ ih => exact (ih i).flip
  | @both X Y f g h j ih ij =>
    change X.I ⊕ Y.I at i
    cases i with
    | inl i => exact (ih i).both j
    | inr i => exact h.both (ij i)

def Binary (f : Func A) := ∀ x, f x = 0 ∨ f x = 1

theorem Read.binary {f : Func A} (h : Read f) : Binary f := by
  induction h with
  | zero | zeroBit => exact fun _ => .inl rfl
  | leaf => intro x;unfold bitVal;split <;> simp
  | flip _ ih => intro x;rcases ih x with e|e <;> simp [neg,e]
  | both _ _ ih ij =>
    intro x
    rcases ih x.1 with e|e <;> rcases ij x.2 with a|a <;> simp [tensor,e,a]
end
end ReadOnce
