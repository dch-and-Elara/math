import Mathlib

/-! Words retain their original position names throughout the proof.
After conditioning, the deleted coordinates are frozen and excluded
from the color counts. Support is counted once per word. -/
namespace Multislice
open Finset
open scoped Classical
noncomputable section

abbrev Word (I B : Type) := I → B
variable {I B P G : Type} [Fintype P] [AddCommGroup G]

def budget (μ : P → ℕ) (j : ℕ) := ∑ a, min j (μ a)
def price (μ : P → ℕ) := ∏ a, (μ a).factorial
def size (μ : P → ℕ) := ∑ a, μ a
def Tall (μ : P → ℕ) (a : P) := ∀ b, μ b ≤ μ a

def content (R : Finset I) (x : Word I B) (b : B) : ℕ :=
  ∑ i ∈ R, if x i = b then 1 else 0

def table (R : Finset I) (c : I → ℕ) (x : Word I B) (j : ℕ) (b : B) : ℕ :=
  ∑ i ∈ R, if c i=j ∧ x i=b then 1 else 0

def Forbidden (R : Finset I) (μ : P → ℕ) (c : I → ℕ) :=
  ∃ t : Finset ℕ, budget μ t.card < (R.filter (fun i => c i ∈ t)).card

def ZeroOn (R : Finset I) (S : Finset (Word I B)) (f : Word I B → G) (c : I → ℕ) : Prop :=
  ∀ x : Word I B, ∑ y ∈ S with table R c y = table R c x, f y = 0

def Checks (R : Finset I) (μ : P → ℕ) (S : Finset (Word I B)) (f : Word I B → G) : Prop :=
  ∀ c : I → ℕ, Forbidden R μ c → ZeroOn R S f c

def Narrow (R : Finset I) (a : ℕ) (S : Finset (Word I B)) (f : Word I B → G) : Prop :=
  ∀ c : I → ℕ, (∀ i ∈ R, c i < a) → ZeroOn R S f c

def letters (S : Finset (Word I B)) (i : I) : Finset B := S.image (· i)
def slice (S : Finset (Word I B)) (i : I) (b : B) := S.filter fun x => x i=b
def frozen (R : Finset I) (S : Finset (Word I B)) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i, i ∉ R → x i = y i
def sameContent (R : Finset I) (S : Finset (Word I B)) :=
  ∀ x ∈ S, ∀ y ∈ S, content R x = content R y

structure Valid (R : Finset I) (μ : P → ℕ) (S : Finset (Word I B)) (f : Word I B → G) : Prop where
  check : Checks R μ S f
  len : R.card = size μ
  const : frozen R S
  fixed : sameContent R S
  nz : ∀ x ∈ S, f x ≠ 0
  ne : S.Nonempty

theorem mem_letters {S : Finset (Word I B)} {x : Word I B} (hx : x ∈ S) (i : I) :
    x i ∈ letters S i := mem_image_of_mem _ hx

@[simp] theorem mem_slice {S : Finset (Word I B)} {x : Word I B} {i : I} {b : B} :
    x ∈ slice S i b ↔ x ∈ S ∧ x i=b := mem_filter

theorem slice_nonempty {S : Finset (Word I B)} {i : I} {b : B} :
    (slice S i b).Nonempty ↔ b ∈ letters S i := by
  simp [Finset.Nonempty,letters]

theorem fiber_sum {α β : Type} {A : Finset α} {k : α → β} {f : α → G}
    (h : ∀ x, ∑ y ∈ A with k y = k x, f y = 0)
    (p : α → Prop) [DecidablePred p]
    (const : ∀ x ∈ A, ∀ y ∈ A, k x = k y → (p x ↔ p y)) :
    (∑ x ∈ A with p x, f x) = 0 := by
  let U := A.filter p
  rw [←sum_fiberwise_of_maps_to (t:=U.image k) (g:=k) (fun i hi => mem_image_of_mem k hi)]
  apply sum_eq_zero
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  have e : U.filter (fun y => k y=k x) = A.filter (fun y => k y=k x) := by
    ext y
    simp only [U,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun g => ⟨⟨g.1,(const _ g.1 _ (mem_filter.mp hx).1 g.2).mpr
      (mem_filter.mp hx).2⟩,g.2⟩⟩
  exact (congrArg (fun T => ∑ y ∈ T, f y) e).trans (h x)

end
end Multislice
