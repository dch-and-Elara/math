import Std

namespace Journal.Cell

universe u

/-- Coefficients of `a + b φ`, with `φ² = φ + 1`. -/
structure Golden where
  a : Int
  b : Int
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

namespace Golden

def ofInt (a : Int) : Golden := ⟨a, 0⟩
def phi : Golden := ⟨0, 1⟩
def psi : Golden := ⟨-1, 1⟩

instance : Add Golden := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg Golden := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul Golden := ⟨fun x y =>
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩

def conjugate (x : Golden) : Golden := ⟨x.a + x.b, -x.b⟩

theorem mul_comm (x y : Golden) : x * y = y * x := by
  change Golden.mk _ _ = Golden.mk _ _
  congr 1 <;> simp only [Int.mul_comm] <;> omega

end Golden

/-- Four coordinates in their physical order. -/
structure Four (α : Type u) where
  x₀ : α
  x₁ : α
  x₂ : α
  x₃ : α
  deriving DecidableEq

namespace Four

def map (f : α → β) (x : Four α) : Four β := ⟨f x.x₀, f x.x₁, f x.x₂, f x.x₃⟩

def get (x : Four α) (i : Fin 4) : α :=
  if i = 0 then x.x₀ else if i = 1 then x.x₁ else if i = 2 then x.x₂ else x.x₃

def permute (p : Four (Fin 4)) (x : Four α) : Four α := p.map x.get

def dot [Add α] [Mul α] (x y : Four α) : α :=
  x.x₀ * y.x₀ + x.x₁ * y.x₁ + x.x₂ * y.x₂ + x.x₃ * y.x₃

def indices : List (Fin 4) := List.ofFn id

def tuples (l : List α) : List (Four α) :=
  l.flatMap fun i => l.flatMap fun j => l.flatMap fun k => l.map fun m => ⟨i, j, k, m⟩

def inversions (p : Four (Fin 4)) : Nat :=
  [decide (p.x₁ < p.x₀), decide (p.x₂ < p.x₀), decide (p.x₃ < p.x₀),
   decide (p.x₂ < p.x₁), decide (p.x₃ < p.x₁), decide (p.x₃ < p.x₂)].countP id

def IsEvenPermutation (p : Four (Fin 4)) : Prop :=
  p.x₀ ≠ p.x₁ ∧ p.x₀ ≠ p.x₂ ∧ p.x₀ ≠ p.x₃ ∧
  p.x₁ ≠ p.x₂ ∧ p.x₁ ≠ p.x₃ ∧ p.x₂ ≠ p.x₃ ∧ p.inversions % 2 = 0

instance (p : Four (Fin 4)) : Decidable p.IsEvenPermutation :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def evenPermutations : List (Four (Fin 4)) :=
  (tuples indices).filter (fun p => decide p.IsEvenPermutation)

theorem mem_tuples {l : List α} {p : Four α} :
    p ∈ tuples l ↔ p.x₀ ∈ l ∧ p.x₁ ∈ l ∧ p.x₂ ∈ l ∧ p.x₃ ∈ l := by
  cases p
  simp [tuples, List.mem_flatMap]
  constructor
  · rintro ⟨_, h₀, _, h₁, _, h₂, _, h₃, rfl, rfl, rfl, rfl⟩
    exact ⟨h₀, h₁, h₂, h₃⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    exact ⟨_, h₀, _, h₁, _, h₂, _, h₃, rfl, rfl, rfl, rfl⟩

theorem mem_evenPermutations {p : Four (Fin 4)} :
    p ∈ evenPermutations ↔ p.IsEvenPermutation := by
  have h (i : Fin 4) : i ∈ indices := by
    rw [indices, List.mem_ofFn]
    exact ⟨i, rfl⟩
  simp [evenPermutations, mem_tuples, h]

theorem evenPermutations_length : evenPermutations.length = 12 := by decide

end Four

open Golden

def signs : List Golden := [ofInt 1, ofInt (-1)]

/-- The manuscript's axes, with all physical coordinates multiplied by two. -/
def axes : List (Four Golden) :=
  Four.indices.flatMap fun i => signs.map fun s =>
    let atAxis := fun j : Fin 4 => if j = i then s * ofInt 2 else ofInt 0
    ⟨atAxis 0, atAxis 1, atAxis 2, atAxis 3⟩

/-- The sixteen signed cube vertices, before division by two. -/
def cube : List (Four Golden) := Four.tuples signs

/-- The even permutations of the eight independently signed golden rows. -/
def gold : List (Four Golden) :=
  Four.evenPermutations.flatMap fun p =>
    signs.flatMap fun s₁ => signs.flatMap fun s₂ => signs.map fun s₃ =>
      p.permute ⟨ofInt 0, s₁, s₂ * phi, s₃ * psi⟩

def doubledRows : List (Four Golden) := axes ++ cube ++ gold

theorem axes_length : axes.length = 8 := by decide
theorem cube_length : cube.length = 16 := by decide
theorem gold_length : gold.length = 96 := by decide
theorem doubledRows_length : doubledRows.length = 120 := by
  rw [doubledRows, List.length_append, List.length_append, axes_length, cube_length, gold_length]

def row (i : Fin 120) : Four Golden :=
  doubledRows.get ⟨i.val, doubledRows_length.symm ▸ i.isLt⟩

theorem row_mem (i : Fin 120) : row i ∈ doubledRows := List.get_mem ..

theorem row_surjective_on {x : Four Golden} (hx : x ∈ doubledRows) :
    ∃ i, row i = x := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
  exact ⟨⟨i, doubledRows_length ▸ hi⟩, he⟩

def distinctDots : List Golden :=
  [ofInt (-4), ofInt 0, ofInt 2, ofInt (-2), ofInt 2 * phi, -(ofInt 2 * phi),
   ofInt 2 * psi, -(ofInt 2 * psi)]

private theorem unitCertificate : doubledRows.all (fun x => decide (x.dot x = ofInt 4)) = true :=
  by decide

theorem doubled_norm (i : Fin 120) : (row i).dot (row i) = ofInt 4 :=
  of_decide_eq_true (List.all_eq_true.mp unitCertificate _ (row_mem i))

/- Each unordered pair is checked once. Both dot products and comparisons use
   the integer coefficients of the quadratic order. -/
private def pairCheck (l : List (Four Golden)) : Bool :=
  match l with
  | [] => true
  | x :: xs => xs.all (fun y => distinctDots.contains (x.dot y)) && pairCheck xs

private theorem pairCheck_spec (l : List (Four Golden)) :
    pairCheck l = true ↔ l.Pairwise (fun x y => x.dot y ∈ distinctDots) := by
  induction l with
  | nil => simp [pairCheck]
  | cons x xs ih => simp [pairCheck, List.pairwise_cons, ih]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem pairCertificate : pairCheck doubledRows = true := by decide +kernel

private theorem doubled_pairwise : doubledRows.Pairwise (fun x y => x.dot y ∈ distinctDots) :=
  (pairCheck_spec _).mp pairCertificate

private theorem doubled_dot_lt_index {i j : Fin 120} (h : i.val < j.val) :
    (row i).dot (row j) ∈ distinctDots :=
  List.pairwise_iff_getElem.mp doubled_pairwise i.val j.val
    (doubledRows_length.symm ▸ i.isLt) (doubledRows_length.symm ▸ j.isLt) h

theorem doubled_dot_cases {i j : Fin 120} (h : i ≠ j) :
    (row i).dot (row j) ∈ distinctDots := by
  have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
  rcases Nat.lt_or_gt_of_ne hv with hl | hl
  · exact doubled_dot_lt_index hl
  · have he (x y : Four Golden) : x.dot y = y.dot x := by
      simp only [Four.dot, Golden.mul_comm]
    rw [he]
    exact doubled_dot_lt_index hl

theorem row_injective : ∀ ⦃i j : Fin 120⦄, row i = row j → i = j := by
  intro i j he
  by_cases h : i = j
  · exact h
  · have hd := doubled_dot_cases h
    rw [he, doubled_norm] at hd
    exact ((by decide : ofInt 4 ∉ distinctDots) hd).elim

#print axioms Four.mem_evenPermutations
#print axioms row_injective
#print axioms doubled_norm
#print axioms doubled_dot_cases

end Journal.Cell
