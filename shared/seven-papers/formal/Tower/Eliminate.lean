import Std

namespace Seven.Tower.Matrix

/-- Number of binary coefficient vectors with prescribed XOR of columns.
A zero column still offers two independent choices. -/
def ways : List Nat → Nat → Nat
  | [], t => if t = 0 then 1 else 0
  | x::xs,t => ways xs t + ways xs (t ^^^ x)

def project (p x : Nat) := if x.testBit p.log2 then x ^^^ p else x

theorem proj_add (p x y : Nat) :
    project p (x ^^^ y) = project p x ^^^ project p y := by
  unfold project
  rw [Nat.testBit_xor]
  cases x.testBit p.log2 <;> cases y.testBit p.log2 <;> simp [Nat.xor_assoc]
  · rw [Nat.xor_comm p y]
  · rw [← Nat.xor_assoc p, Nat.xor_comm p y, Nat.xor_assoc y,Nat.xor_self,Nat.xor_zero]

theorem zero_iff {p : Nat} (hp : p ≠ 0) (x : Nat) :
    project p x = 0 ↔ x = 0 ∨ x = p := by
  constructor
  · unfold project
    split
    · intro h
      right
      have he := congrArg (· ^^^ p) h
      simpa [Nat.xor_assoc] using he
    · exact Or.inl
  · rintro (rfl|rfl) <;> simp [project,Nat.testBit_log2 hp]

theorem fibers {p : Nat} (hp : p ≠ 0) (xs : List Nat) (t : Nat) :
    ways (xs.map (project p)) (project p t) = ways xs t + ways xs (t ^^^ p) := by
  induction xs generalizing t with
  | nil =>
    have hx : t ^^^ p = 0 ↔ t = p := by
      constructor
      · intro h
        simpa [Nat.xor_assoc] using congrArg (· ^^^ p) h
      · intro h; simp [h]
    simp only [List.map_nil, ways, zero_iff hp,hx]
    by_cases e : t = 0
    · simp [e,Ne.symm hp]
    · simp [e]
  | cons x xs ih =>
    rw [List.map_cons,ways,← proj_add,ih,ih,ways,ways, Nat.xor_assoc t p x,
        Nat.xor_comm p x,← Nat.xor_assoc t x p]
    omega

def nullity : Nat → List Nat → Nat
  | 0,_ => 0
  | _+1,[] => 0
  | n+1,p::xs =>
    if p = 0 then nullity n xs + 1 else nullity n (xs.map (project p))

theorem elimination (n : Nat) (xs : List Nat) (hn : xs.length = n) :
    ways xs 0 = 2 ^ nullity n xs := by
  induction n generalizing xs with
  | zero => simp [List.length_eq_zero_iff.mp hn,ways,nullity]
  | succ n ih =>
    cases xs with
    | nil => simp at hn
    | cons p xs =>
      simp only [List.length_cons,Nat.succ.injEq] at hn
      by_cases h : p = 0
      · simp [h,nullity,ways,ih xs hn,Nat.pow_succ,Nat.mul_two]
      · have e := fibers h xs 0
        rw [show project p 0 = 0 by simp [project]] at e
        rw [ways,← e,nullity,ite_eq_right h]
        exact ih _ (by simpa using hn)

#print axioms elimination
end Seven.Tower.Matrix
