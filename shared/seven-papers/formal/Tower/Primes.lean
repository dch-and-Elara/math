import Tower.Local
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

namespace Seven.Tower.Primes
open Finset

abbrev Quad := Bool × Bool × Bool × Bool
abbrev even (u : Quad) := (u.1 ^^ u.2.1 ^^ u.2.2.1 ^^ u.2.2.2) = false
def toggle (x : Bool) : Quad := (x,false,x,false)
def flip (u : Quad) : Quad :=
  (u.1 ^^ u.2.1,u.2.1 ^^ u.1,u.2.2.1 ^^ u.2.2.2,u.2.2.2 ^^ u.2.2.1)

theorem lifts (x : Bool) : even (toggle x) ∧ flip (toggle x) = (x,x,x,x) := by
  cases x <;> decide

theorem only_flips (u : Quad) : even u → ∃ t : Bool, flip u = (t,t,t,t) := by
  obtain ⟨a,b,c,d⟩ := u
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Edge-parity tests on a square kill precisely the constant vectors. -/
theorem kernel (u : Quad) :
    ((u.1 ^^ u.2.1) = false ∧ (u.2.1 ^^ u.2.2.1) = false ∧
     (u.2.2.1 ^^ u.2.2.2) = false ∧ (u.2.2.2 ^^ u.1) = false) ↔
     ∃ t : Bool, u = (t,t,t,t) := by
  obtain ⟨a,b,c,d⟩ := u
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Arithmetic conditions on the old support and on Frobenius lifting.
The lifting assertion is required for one finite set at a time. -/
structure Data where
  good : ℕ → Prop
  side : ℕ → Bool
  edge : ℕ → ℕ → Bool
  prime : ∀ i, good i → Nat.Prime i
  symm : ∀ i j, good i → good j → i ≠ j → edge i j = edge j i
  p0 : good 797 ∧ side 797 = false
  q0 : good 1181 ∧ side 1181 = true
  seed : edge 797 1181 = true
  lift : ∀ (s : Finset ℕ), (∀ i ∈ s, good i) → ∀ c, ∃ start : ℕ → Bool,
    ∀ u : ℕ → Quad, (∀ i ∈ s, even (u i)) →
    ∃ v, good v ∧ side v = c ∧ ∀ i ∈ s, i < v ∧ edge i v = (start i ^^ (flip (u i)).1)

namespace Data
variable (D : Data)

theorem choose (s : Finset ℕ) (c : Bool) (want : ℕ → Bool) :
    ∃ v, D.good v ∧ D.side v = c ∧
      ∀ i ∈ s, D.good i → i < v ∧ D.edge i v = want i := by
  classical
  let t := s.filter D.good
  obtain ⟨a,h⟩ := D.lift t (fun _ hi => (mem_filter.mp hi).2) c
  obtain ⟨v,hv,hc,hb⟩ := h (fun i => toggle (a i ^^ want i)) (fun _ _ => (lifts _).1)
  refine ⟨v,hv,hc,fun i hi hg => ?_⟩
  obtain ⟨hlt,he⟩ := hb i (mem_filter.mpr ⟨hi,hg⟩)
  exact ⟨hlt, by rw [he,(lifts _).2]; simp⟩

def color (n : ℕ) := decide (n%2 = 1)

noncomputable def next (n : ℕ) (prev : ∀ i, i < n → ℕ) : ℕ :=
  if n = 0 then 797 else if n = 1 then 1181 else
  Classical.choose (D.choose (univ.image (fun i : Fin n => prev i i.isLt)) (color n)
    (fun i => !D.side i && color n))

noncomputable def seq (n : ℕ) : ℕ :=
  Nat.strongRecOn (motive := fun _ => ℕ) n D.next

lemma seq_eq (n : ℕ) : D.seq n = D.next n (fun i _ => D.seq i) := Nat.strongRecOn_eq _ _

@[simp] lemma zero : D.seq 0 = 797 := by rw [seq_eq]; simp [next]
@[simp] lemma one : D.seq 1 = 1181 := by rw [seq_eq]; simp [next]

lemma tail (n : ℕ) (hn : 2 ≤ n) :
    D.good (D.seq n) ∧ D.side (D.seq n) = color n ∧
    ∀ i < n, D.good (D.seq i) → D.seq i < D.seq n ∧
      D.edge (D.seq i) (D.seq n) = (!D.side (D.seq i) && color n) := by
  have h := Classical.choose_spec (D.choose (univ.image (fun i : Fin n => D.seq i)) (color n)
    (fun i => !D.side i && color n))
  rw [D.seq_eq n]
  simp only [next, ite_eq_right (show n ≠ 0 by omega), ite_eq_right (show n ≠ 1 by omega)]
  exact ⟨h.1,h.2.1,fun i hi => h.2.2 _ (mem_image.mpr ⟨⟨i,hi⟩,mem_univ _,rfl⟩)⟩

lemma ok (n : ℕ) : D.good (D.seq n) ∧ D.side (D.seq n) = color n := by
  by_cases hn : 2 ≤ n
  · exact ⟨(D.tail _ hn).1,(D.tail _ hn).2.1⟩
  rcases show n=0 ∨ n=1 by omega with rfl | rfl
  · rw [D.zero]; exact D.p0
  · rw [D.one]; exact D.q0

lemma earlier {i j : ℕ} (h : i < j) :
    D.seq i < D.seq j ∧ D.edge (D.seq i) (D.seq j) = (!color i && color j) := by
  by_cases hj : 2 ≤ j
  · simpa only [(D.ok i).2] using (D.tail j hj).2.2 i h (D.ok i).1
  have : j = 1 := by omega
  have : i = 0 := by omega
  subst i j
  rw [D.zero,D.one]
  exact ⟨by decide,D.seed⟩

lemma increasing : StrictMono D.seq := fun _ _ h => (D.earlier h).1

noncomputable def P (i : ℕ) := D.seq (2*i)
noncomputable def Q (i : ℕ) := D.seq (2*i+1)

@[simp] lemma colorP (i : ℕ) : color (2*i) = false := by simp [color]
@[simp] lemma colorQ (i : ℕ) : color (2*i+1) = true := by simp [color,Nat.add_mod]

lemma above (i j : ℕ) : D.edge (D.P i) (D.Q j) = decide (i ≤ j) := by
  unfold P Q
  by_cases h : i ≤ j
  · rw [(D.earlier (show 2*i < 2*j+1 by omega)).2]
    simp [h]
  · have H : 2*j+1 < 2*i := by omega
    rw [D.symm _ _ (D.ok _).1 (D.ok _).1 (D.increasing H).ne', (D.earlier H).2]
    simp [h]

theorem triangular {j : Type} [LinearOrder j] (e : j ↪o ℕ) (i k : j) :
    D.edge (D.P (e i)) (D.Q (e k)) = decide (i ≤ k) ∧
    D.edge (D.Q (e k)) (D.P (e i)) = decide (i ≤ k) := by
  have hne : D.Q (e k) ≠ D.P (e i) := D.increasing.injective.ne (by omega)
  rw [D.symm (D.Q (e k)) (D.P (e i)) (D.ok _).1 (D.ok _).1 hne,D.above]
  simp

theorem same (i j : ℕ) (hi : i < j) :
    D.edge (D.P i) (D.P j) = false ∧ D.edge (D.Q i) (D.Q j) = false := by
  unfold P Q
  rw [(D.earlier (show 2*i < 2*j by omega)).2,(D.earlier (show 2*i+1 < 2*j+1 by omega)).2]
  simp

#print axioms triangular
end Data
end Seven.Tower.Primes
