import Article.Fourier

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

abbrev Mat (I : Type) := I→I→ℂ

def tr (H : Mat I) : Mat I := fun i j => H j i
@[simp] theorem tr_tr (H : Mat I) : tr (tr H)=H := rfl

def quot (v w : I→ℂ) := fun j => v j / w j
def Cells (H : Mat I) := ∀ i,UnitVec (H i)
structure Torus (o : I) (H : Mat I) : Prop where
  on : Cells H
  row : ∀ j,H o j=1
  col : ∀ i,H i o=1

def twist (H : Mat I) (R S : Finset I) (z : ℂ) : Mat I :=
  fun i j => if i∈R ∧ j∈S then H i j*z else H i j

structure Shape (q : ℕ) (o : I) (R S : Finset I) : Prop where
  Rsize : R.card=q
  Ssize : S.card=q
  first : o∉R
  initial : o∉S

def Admissible (q : ℕ) (o : I) (K : Mat I) (R S : Finset I) :=
  Shape q o R S ∧ ∀ i∈R,∀ h,h∉R → Uniform q 1 S (quot (K i) (K h))

variable {o : I} {H K : Mat I} {R S : Finset I} {v u : I→ℂ}

theorem Torus.flip (a : Torus o H) : Torus o (tr H) :=
  ⟨fun _ _ => a.on _ _,a.col,a.row⟩

theorem Torus.reverse (a : Torus o H) (t : Shape q o R S) (h : On z) :
    Torus o (twist H R S z) := by
  refine ⟨fun i j => ?_,?_,?_⟩
  · unfold twist;split;exact (a.on i j).mul h;exact a.on i j
  · intro j;simp [twist,t.first,a.row]
  intro i;simp [twist,t.initial,a.col]

theorem twist_mul (H : Mat I) (R S : Finset I) (z w : ℂ) :
    twist (twist H R S z) R S w=twist H R S (z*w) := by
  ext i j : 2;unfold twist;split <;> simp [*,mul_assoc]

@[simp] theorem twist_one (H : Mat I) (R S : Finset I) : twist H R S 1=H := by
  ext i j : 2;simp [twist]

theorem quot_on (a : UnitVec v) (c : UnitVec u) : UnitVec (quot v u) :=
  fun i => (a i).div (c i)

theorem quot_root (a : ∀ i,v i^q=1) (c : ∀ i,u i^q=1) (i) :
    (quot v u i)^q=1 := by rw [quot,div_pow,a,c,div_one]

variable [Fintype I]

def sums (H : Mat I) (k : ℕ) (i h : I) := ∑ j,(quot (H i) (H h) j)^k

def Rows (q : ℕ) (H : Mat I) := ∀ i h,i≠h → ∀ k : ℕ, 0<k → k<q → sums H k i h = 0

def Solution (q : ℕ) (o : I) (H : Mat I) := Torus o H ∧ Rows q H

structure Seed (q m : ℕ) (o : I) (K : Mat I) : Prop where
  torus : Torus o K
  powers : ∀ i j,K i j^q=1
  balanced : ∀ i h,i≠h → Uniform q m univ (quot (K i) (K h))

def Approx (q : ℕ) (ε : ℝ) (H : Mat I) :=
  ∀ i h,i≠h → Moment q ε (quot (H i) (H h))

theorem quot_prod (v w : I→ℂ) : product (quot v w)=product v/product w := by
  simp [product,quot,prod_div_distrib]

theorem Seed.exact {m : ℕ} (a : Seed q m o K) : Solution q o K :=
  ⟨a.torus,fun i h b _ p k => (a.balanced i h b).vanish p k⟩

omit [Fintype I] in
theorem same_quot (H : Mat I) (c : On z) {i h : I} (t : i∈R ↔ h∈R) (S : Finset I) :
    quot (twist H R S z i) (twist H R S z h) = quot (H i) (H h) := by
  ext j
  simp only [quot,twist,t]
  split
  · rw [mul_div_mul_right _ _ c.nz]
  rfl

omit [Fintype I] in
theorem cross_quot {i h : I} (a : i∈R) (b : h∉R) (S : Finset I) (j : I) :
    quot (twist H R S z i) (twist H R S z h) j =
      if j∈S then z*quot (H i) (H h) j else quot (H i) (H h) j := by
  simp only [quot,twist,a,b,false_and,true_and,↓reduceIte]
  split <;> ring

end
end PhasePowers
