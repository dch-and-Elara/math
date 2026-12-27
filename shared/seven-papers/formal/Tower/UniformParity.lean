import Tower.Packets
import Tower.Primes
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
namespace Seven.Tower.Uniform
open Seven.Tower.Primes Seven.Tower.Packets
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

abbrev Sign := Multiplicative (ZMod 2)
def tok (e : Bool) : Sign := if e then Multiplicative.ofAdd 1 else 1
def readBit (s : Sign) := decide (s ≠ 1)

@[simp] lemma tok_false : tok false = 1 := rfl
@[simp] lemma tok_xor (x y : Bool) : tok (x ^^ y) = tok x * tok y := by
  cases x <;> cases y <;> decide
@[simp] lemma read_tok (x : Bool) : readBit (tok x) = x := by cases x <;> decide
@[simp] lemma tok_read (x : Sign) : tok (readBit x) = x := by
  have h : ∀ z : ZMod 2, tok (readBit (Multiplicative.ofAdd z)) = Multiplicative.ofAdd z := by decide
  exact h (Multiplicative.toAdd x)
lemma tok_inj : Function.Injective tok := Function.LeftInverse.injective read_tok
@[simp] lemma read_one : readBit 1 = false := rfl
@[simp] lemma read_mul (x y : Sign) : readBit (x*y) = (readBit x ^^ readBit y) := by
  apply tok_inj; simp

def useBit {M : Type*} [One M] (g : M) (b : Bool) := if b then g else 1
@[simp] lemma use_zero {M : Type*} [One M] (g : M) : useBit g false = 1 := rfl
@[simp] lemma use_one {M : Type*} [One M] (g : M) : useBit g true = g := rfl
@[simp] lemma map_use {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) (g : M) (b : Bool) :
    f (useBit g b) = useBit (f g) b := by cases b <;> simp
@[simp] lemma read_use (x : Sign) (b : Bool) : readBit (useBit x b) = (b && readBit x) := by
  cases b <;> simp
lemma tok_and (x y : Bool) : tok (x && y) = useBit (tok y) x := by cases x <;> simp

abbrev Index (n : ℕ) := Fin n × Bool
abbrev Bits (n : ℕ) := Index n → Bool
variable {n : ℕ}

def cols (x : Bits n) (i : Fin n) : Column := (x (i,false),x (i,true))
def total (x : Bits n) (c : Bool) := readBit (∏ i : Fin n, tok (x (i,c)))
def full (x : Bits n) := readBit (∏ i, tok (x i))

lemma pair_prod {M : Type*} [CommMonoid M] (f : Index n → M) :
    ∏ i, f i = (∏ i : Fin n, f (i,false)) * ∏ i : Fin n, f (i,true) := by
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,mul_comm (f (_,true)) (f (_,false)),Finset.prod_mul_distrib]

lemma full_total (x : Bits n) : full x = (total x false ^^ total x true) := by
  rw [full,pair_prod,read_mul]; rfl

lemma parity_fn (f : Column → Bool) (g : Fin n → Column) :
    parity f (List.ofFn g) = readBit (∏ i, tok (f (g i))) := by
  induction n with
  | zero => simp [parity]
  | succ n ih => rw [List.ofFn_succ,parity,Fin.prod_univ_succ,read_mul,read_tok,ih]

lemma fst_parity (x : Bits n) : parity Prod.fst (List.ofFn (cols x)) = total x false :=
  parity_fn _ _
lemma snd_parity (x : Bits n) : parity Prod.snd (List.ofFn (cols x)) = total x true :=
  parity_fn _ _

def tail (x : Bits (n+1)) : Bits n := fun i => x (i.1.succ,i.2)
lemma cols_tail (x : Bits (n+1)) :
    List.ofFn (cols x) = cols x 0 :: List.ofFn (cols (tail x)) :=
  List.ofFn_succ
lemma total_succ (x : Bits (n+1)) (c : Bool) :
    total x c = (x (0,c) ^^ total (tail x) c) := by
  rw [total,Fin.prod_univ_succ,read_mul,read_tok]; rfl

def tri (p q u : Bool) (x : Bits n) :=
  ∀ i : Fin n, (∏ j : Fin n, tok (decide (i ≤ j) && x (j,true))) = tok p ∧
    tok u * (∏ j : Fin n, tok (decide (j ≤ i) && x (j,false))) = tok q

lemma tri_iff (p q u : Bool) (x : Bits n) :
    tri p q u x ↔ rows p q u (List.ofFn (cols x)) := by
  induction n generalizing u with
  | zero => simp [tri,rows]
  | succ n ih =>
    rw [cols_tail,rows,← ih, snd_parity]
    change tri p q u x ↔ (x (0,true) ^^ total (tail x) true) = p ∧
      (u ^^ x (0,false)) = q ∧ tri p q (u ^^ x (0,false)) (tail x)
    rw [← total_succ,← tok_inj.eq_iff (a:=total x true),← tok_inj.eq_iff (a:=u ^^ _)]
    simp only [tri,Fin.forall_fin_succ,Fin.prod_univ_succ,Fin.succ_le_succ_iff,
      Fin.zero_le,show ∀ i : Fin n, decide (i.succ ≤ 0) = false by intro i; simp,
      decide_true,Bool.true_and,Bool.false_and,
      tok_false,Finset.prod_const_one,mul_one,one_mul,tok_xor,mul_assoc,total,tok_read,tail]
    tauto

def family (D : Data) (e : Fin n ↪o ℕ) (i : Index n) :=
  if i.2 then D.Q (e i.1) else D.P (e i.1)

lemma family_ok (D : Data) (e : Fin n ↪o ℕ) (i : Index n) :
    D.good (family D e i) ∧ D.side (family D e i) = i.2 := by
  obtain ⟨i,c⟩ := i
  cases c
  · simpa [family,Data.P] using D.ok (2*e i)
  · simpa [family,Data.Q] using D.ok (2*e i+1)

lemma family_injective (D : Data) (e : Fin n ↪o ℕ) : Function.Injective (family D e) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  have he : c=d := (family_ok _ e _).2.symm.trans ((congrArg D.side h).trans (family_ok _ _ _).2)
  subst d
  suffices e i = e j by rw [e.injective this]
  cases c <;> simp only [family,Data.P,Data.Q,ite_true,Bool.false_eq_true,ite_false] at h <;>
    have := D.increasing.injective h <;> omega

/-- The diagonal is excluded before the product is evaluated. -/
def incoming (D : Data) (v : Index n → ℕ) (i : Index n) (x : Bits n) :=
  ∏ j, tok (decide (j ≠ i) && D.edge (v j) (v i) && x j)

lemma no_same (D : Data) (e : Fin n ↪o ℕ) (c : Bool) (i j : Fin n) (h : i ≠ j) :
    D.edge (family D e (i,c)) (family D e (j,c)) = false := by
  suffices ∀ i j : Fin n, i < j → D.edge (family D e (i,c)) (family D e (j,c)) = false by
    rcases lt_or_gt_of_ne h with ht|ht
    · exact this i j ht
    rw [D.symm _ _ (family_ok _ _ _).1 (family_ok _ _ _).1
      (fun eq => h (congrArg Prod.fst (family_injective D e eq)))]
    exact this j i ht
  intro i j hij
  have he := D.same _ _ (e.strictMono hij)
  cases c
  · exact he.1
  · exact he.2

lemma incoming_rows (D : Data) (e : Fin n ↪o ℕ) (p q : Bool) (x : Bits n) :
    (∀ i, incoming D (family D e) i x = tok (if i.2 then q else p)) ↔
      rows p q false (List.ofFn (cols x)) := by
  have hz (i j : Fin n) (c : Bool) :
      tok (decide ((j,c) ≠ (i,c)) && D.edge (family D e (j,c)) (family D e (i,c)) &&
        x (j,c)) = 1 := by
    by_cases h : j=i
    · subst j; simp
    simp [no_same D e c j i h]
  rw [← tri_iff]
  have hq (i j : Fin n) :
      D.edge (family D e (j,true)) (family D e (i,false)) = decide (i ≤ j) :=
    (D.triangular e i j).2
  have hp (i j : Fin n) :
      D.edge (family D e (j,false)) (family D e (i,true)) = decide (j ≤ i) :=
    (D.triangular e j i).1
  simp only [Prod.forall,Bool.forall_bool,incoming,pair_prod,hz,hp,hq,
    show ∀ i j : Fin n, decide ((j,true) ≠ (i,false)) = true from fun _ _ => by simp,
    show ∀ i j : Fin n, decide ((j,false) ≠ (i,true)) = true from fun _ _ => by simp,
    Bool.true_and,Finset.prod_const_one,one_mul,mul_one,tri,tok_false,ite_true,
    Bool.false_eq_true,ite_false]

#print axioms incoming_rows
end
end Seven.Tower.Uniform
