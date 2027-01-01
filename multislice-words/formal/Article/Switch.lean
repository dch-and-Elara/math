import Article.Holes

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1150000
variable {I B P G : Type} [Fintype P] [Fintype B] [AddCommGroup G]
    {R : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {μ : P → ℕ}
    {a : P} {i j : I} {b c t : B} {x : Word I B}

def Other (R : Finset I) (S : Finset (Word I B)) (n : ℕ) (i : I) :=
  (R.erase i).filter fun j => Full R S n j

structure Change (R : Finset I) (μ : P → ℕ) (S : Finset (Word I B))
    (f : Word I B → G) (a : P) (i : I) (b c : B) : Prop where
  H : Top R μ S f a
  pivot : Full R S (μ a) i
  old : b∈letters S i
  new : c∈letters S i
  ne : b≠c

namespace Change
variable (D : Change R μ S f a i b c)
local notation "U" => Other R S (μ a) i
local notation "L" => row S i b
local notation "N" => row S i c

def left (D : Change R μ S f a i b c) (j : I) : B :=
  if h : j ∈ U then
    (D.H.hole D.pivot D.new (mem_filter.mp h).2 (mem_erase.mp (mem_filter.mp h).1).1).choose
  else b

def right (D : Change R μ S f a i b c) (j : I) : B :=
  if h : j ∈ U then
    (D.H.hole D.pivot D.old (mem_filter.mp h).2 (mem_erase.mp (mem_filter.mp h).1).1).choose
  else c

theorem old_hole (hj : j∈U) :
    D.right j ∈ letters S j ∧ L j = (letters S j).erase (D.right j) := by
  rw [right,dite_eq_left hj]
  exact (D.H.hole D.pivot D.old (mem_filter.mp hj).2 (mem_erase.mp (mem_filter.mp hj).1).1).choose_spec

theorem new_hole (hj : j∈U) :
    D.left j ∈ letters S j ∧ N j = (letters S j).erase (D.left j) := by
  rw [left,dite_eq_left hj]
  exact (D.H.hole D.pivot D.new (mem_filter.mp hj).2 (mem_erase.mp (mem_filter.mp hj).1).1).choose_spec

theorem left_not (hj : j∈U) : D.left j ∉ N j := by rw [(D.new_hole hj).2];simp
theorem right_not (hj : j∈U) : D.right j ∉ L j := by rw [(D.old_hole hj).2];simp

theorem different (hj : j∈U) : D.left j≠D.right j := by
  intro e
  exact D.ne (D.H.no_rectangle D.pivot (mem_filter.mp hj).2
    (mem_erase.mp (mem_filter.mp hj).1).1 (D.new_hole hj).1 D.old D.new
    (e.symm ▸ D.right_not hj) (D.left_not hj))

theorem left_mem (hj : j∈U) : D.left j ∈ L j := by
  rw [(D.old_hole hj).2]
  exact mem_erase.mpr ⟨D.different hj,(D.new_hole hj).1⟩

theorem right_mem (hj : j∈U) : D.right j ∈ N j := by
  rw [(D.new_hole hj).2]
  exact mem_erase.mpr ⟨(D.different hj).symm,(D.old_hole hj).1⟩

def marks (D : Change R μ S f a i b c) (x : Word I B) :=
  (U).filter fun j => x j=D.left j

theorem marked {x : Word I B} : j∈D.marks x ↔ j∈U ∧ x j=D.left j := mem_filter

def replace (D : Change R μ S f a i b c) (x : Word I B) (j : I) :=
  if j=i then c else if j∈D.marks x then D.right j else x j

theorem replaced (x : Word I B) : D.replace x i=c := by simp [replace]
theorem onMark (hj : j∈D.marks x) : D.replace x j = D.right j := by
  have n := (mem_erase.mp (mem_filter.mp (D.marked.mp hj).1).1).1
  simp [replace,n,hj]
theorem away (n : j≠i) (h : j∉D.marks x) : D.replace x j = x j := by simp [replace,n,h]

theorem outside (n : j∉R) : D.replace x j = x j :=
  D.away (fun e => n (e.symm ▸ D.pivot.1)) (fun h => n (mem_filter.mp (D.marked.mp h).1).2.1)

theorem kept (hx : x∈slice S i b) (hj : j∈R) (n : j≠i) (h : j∉D.marks x) : x j∈N j := by
  have e := mem_letters (mem_slice.mp hx).1 j
  by_cases v : Full R S (μ a) j
  · have u : j∈U := mem_filter.mpr ⟨mem_erase.mpr ⟨n,hj⟩,v⟩
    rw [(D.new_hole u).2]
    exact mem_erase.mpr ⟨fun eq => h (D.marked.mpr ⟨u,eq⟩),e⟩
  rw [D.H.nonfull D.pivot D.new hj n v]
  exact e

theorem valid_target (hx : x∈slice S i b) (hj : j∈R) (n : j≠i) : D.replace x j∈N j := by
  by_cases h : j∈D.marks x
  · rw [D.onMark h];exact D.right_mem (D.marked.mp h).1
  rw [D.away n h];exact D.kept hx hj n h

theorem absent (hx : x∈S) (hj : j∈R) (n : j≠i) (e : x j∉N j) : j∈D.marks x := by
  have t := mem_letters hx j
  by_cases v : Full R S (μ a) j
  · have u : j∈U := mem_filter.mpr ⟨mem_erase.mpr ⟨n,hj⟩,v⟩
    rw [(D.new_hole u).2] at e
    exact D.marked.mpr ⟨u,not_ne_iff.mp (fun l => e (mem_erase.mpr ⟨l,t⟩))⟩
  rw [D.H.nonfull D.pivot D.new hj n v] at e
  exact (e t).elim

end Change
end
end Multislice
