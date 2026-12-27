import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.FinCases

/-! The exponent argument for a character sum with three order-four planes
and arbitrary elementary summands. Only the character identities and the
three independent order-two labels are inputs, not ranks of upper images. -/
namespace Seven.Tower.Height

abbrev Bit := ZMod 2
abbrev V := Bit × Bit × Bit
abbrev Plane := ZMod 4 × ZMod 4
abbrev High := Plane × Plane × Plane

def reduce4 : ZMod 4 →+* Bit := ZMod.castHom (by decide : 2 ∣ 4) _
def lift2 (a : Bit) : ZMod 4 := 2 * (a.val : ZMod 4)

theorem lift_reduce (a : ZMod 4) : lift2 (reduce4 a) = a + a := by
  fin_cases a <;> decide

def halfBits (v : High) : (Bit × Bit) × (Bit × Bit) × (Bit × Bit) :=
  ((reduce4 v.1.1, reduce4 v.1.2), (reduce4 v.2.1.1,reduce4 v.2.1.2),
    (reduce4 v.2.2.1, reduce4 v.2.2.2))

def encode (w : (Bit × Bit) × (Bit × Bit) × (Bit × Bit)) : High :=
  ((lift2 w.1.1,lift2 w.1.2), (lift2 w.2.1.1,lift2 w.2.1.2),
   (lift2 w.2.2.1,lift2 w.2.2.2))

theorem double_high (v : High) : encode (halfBits v) = v + v := by
  simp [encode,halfBits,lift_reduce]
  rfl

/-- Rational order-two labels in the order (79,h), (19,h), (19,79).
The coordinates of the output are 19, 79, h in that order. -/
def merge (w : (Bit × Bit) × (Bit × Bit) × (Bit × Bit)) : V :=
  (w.2.1.1 + w.2.2.1, w.1.1 + w.2.2.2, w.1.2 + w.2.1.2)

def adj (v : V) : (Bit × Bit) × (Bit × Bit) × (Bit × Bit) :=
  ((v.2.2,v.2.1), (v.2.2,v.1), (v.2.1,v.1))

def even (x y : Bit) : V := (x,y,x+y)
def first (v : V) := v.2.2 + v.2.1
def second (v : V) := v.2.2 + v.1
def dot (u v : V) : Bit := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

theorem contract (v : V) : merge (adj v) = even (first v) (second v) := by
  rcases v with ⟨a,b,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

variable {T C : Type} [AddCommGroup T] [AddCommGroup C]

/-- Explicit arithmetic inputs at a fixed stage. The adjoint identity is
tested against each of the six doubled coordinates of the rational source.
The pairing characters are evaluations against (19,79,h) on upper Sha. -/
structure Transfer (n : ℕ) (T C : Type) [AddCommGroup T] [AddCommGroup C] where
  norms : T →+ High × C
  res : High × C →+ T
  labels : V →+ T
  ev : T →+ V
  elementary : ∀ c : C, c+c=0
  composite : ∀ t, res (norms t) = (2^n : ℕ) • t
  restrictions : ∀ w, res (encode w,0) = labels (merge w)
  adjoint : ∀ t, halfBits (norms t).1 = adj (ev t)
  independent : Function.Injective labels
  separates : ∀ u, (∀ t, dot u (ev t) = 0) → labels u = 0

variable {n : ℕ} (D : Transfer n T C)

theorem image_formula (t : T) :
    (2^(n+1) : ℕ) • t = D.labels (even (first (D.ev t)) (second (D.ev t))) := by
  have eq : D.norms t + D.norms t = (encode (halfBits (D.norms t).1), (0:C)) := by
    ext1
    · exact (double_high _).symm
    · exact D.elementary _
  rw [pow_succ', mul_smul, two_smul, ← D.composite, ← map_add, eq,
      D.restrictions, D.adjoint, contract]

include D in
theorem killed (t : T) : (2^(n+2) : ℕ) • t = 0 := by
  have h (v : V) : v + v = 0 := by
    rcases v with ⟨a,b,c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  rw [pow_succ', mul_smul, two_smul, image_formula D, ← map_add, h, map_zero]

private theorem bit_case (b : Bit) : b = 0 ∨ b = 1 := by
  fin_cases b
  · left; rfl
  · right; rfl

private theorem add_first (x y : V) : first (x+y) = first x + first y :=
  add_add_add_comm _ _ _ _
private theorem add_second (x y : V) : second (x+y) = second x + second y :=
  add_add_add_comm _ _ _ _

include D in
private theorem realize (u : V) (hu : u ≠ 0) : ∃ t, dot u (D.ev t) = 1 := by
  by_contra h
  have hz := D.separates u fun t =>
    (bit_case _).resolve_right fun e => h ⟨t,e⟩
  exact hu (D.independent (hz.trans (map_zero _).symm))

theorem onto_pair (x y : Bit) : ∃ t, first (D.ev t) = x ∧ second (D.ev t) = y := by
  obtain ⟨a,ha⟩ := realize D (0,1,1) (by decide)
  obtain ⟨b,hb⟩ := realize D (1,0,1) (by decide)
  obtain ⟨c,hc⟩ := realize D (1,1,0) (by decide)
  have ha' : first (D.ev a) = 1 := by simpa [first,dot,add_comm] using ha
  have hb' : second (D.ev b) = 1 := by simpa [second,dot,add_comm] using hb
  have hc' : first (D.ev c) + second (D.ev c) = 1 := by
    have H (v : V) : first v + second v = dot (1,1,0) v := by
      rcases v with ⟨r,s,t⟩
      fin_cases r <;> fin_cases s <;> fin_cases t <;> decide
    rw [H,hc]
  have onezero : ∃ r, first (D.ev r) = 1 ∧ second (D.ev r) = 0 := by
    rcases bit_case (second (D.ev a)) with ha0 | ha1
    · exact ⟨a,ha',ha0⟩
    rcases bit_case (first (D.ev c)) with hc0 | hc1
    · rw [hc0,zero_add] at hc'
      exact ⟨a+c,by rw [map_add,add_first,ha',hc0,add_zero],
        by rw [map_add,add_second,ha1,hc']; decide⟩
    · rw [hc1] at hc'
      exact ⟨c,hc1,add_left_cancel (hc'.trans (add_zero _).symm)⟩
  obtain ⟨r,hr,hr'⟩ := onezero
  have zeroone : ∃ s, first (D.ev s) = 0 ∧ second (D.ev s) = 1 := by
    rcases bit_case (first (D.ev b)) with hb0 | hb1
    · exact ⟨b,hb0,hb'⟩
    exact ⟨b+r,by rw [map_add,add_first,hb1,hr]; decide,
      by rw [map_add,add_second,hb',hr',add_zero]⟩
  obtain ⟨s,hs,hs'⟩ := zeroone
  rcases bit_case x with rfl | rfl <;> rcases bit_case y with rfl | rfl
  · exact ⟨0,by rw [map_zero]; decide,by rw [map_zero]; decide⟩
  · exact ⟨s,hs,hs'⟩
  · exact ⟨r,hr,hr'⟩
  · exact ⟨r+s, by rw [map_add,add_first,hr,hs,add_zero],
      by rw [map_add,add_second,hr',hs',zero_add]⟩

theorem top_exact :
    Set.range (fun t : T => (2^(n+1) : ℕ) • t) =
      Set.range (fun p : Bit × Bit => D.labels (even p.1 p.2)) := by
  ext t
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨(first (D.ev s),second (D.ev s)),(image_formula D s).symm⟩
  · rintro ⟨⟨x,y⟩,rfl⟩
    obtain ⟨s,hx,hy⟩ := onto_pair D x y
    exact ⟨s,by dsimp; rw [image_formula D,hx,hy]⟩

include D in
theorem exact_order : ∃ t : T, addOrderOf t = 2^(n+2) := by
  obtain ⟨s,hx,hy⟩ := onto_pair D 1 0
  have nz : (2^(n+1) : ℕ) • s ≠ 0 := by
    rw [image_formula D,hx,hy]
    intro he
    exact (by decide : even 1 0 ≠ 0) (D.independent (he.trans (map_zero _).symm))
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨s,addOrderOf_eq_prime_pow nz (killed D s)⟩

#print axioms top_exact
#print axioms exact_order
end Seven.Tower.Height
