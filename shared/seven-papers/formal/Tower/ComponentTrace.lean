import Tower.ThreeChars
import Tower.Combined
import Tower.PlaneValues

namespace Seven.Tower
open Seven.Characters Finset
noncomputable section

/-- Componentwise quadratic base change, in the coordinates of the splitting field.
The transfer comparison is the individual restriction/corestriction identity. -/
structure Components {n : ℕ} (S : Cube n → Type) [∀ a, AddCommGroup (S a)]
    (T : Type) [AddCommGroup T] where
  action : Cube n → T →+ T
  unit : action 0 = AddMonoidHom.id T
  cor : ∀ a, T →+ S a
  res : ∀ a, S a →+ T
  mackey : ∀ a t, res a (cor a t) = signedTrace action a t

namespace Components
variable {n : ℕ} {S : Cube n → Type} [∀ a, AddCommGroup (S a)]
  {T : Type} [AddCommGroup T] (D : Components S T)

theorem sum (t : T) : ∑ a, D.res a (D.cor a t) = (2^n : ℕ) • t := by
  simp_rw [D.mackey]
  exact signed_trace_total D.action D.unit t

def normAll : T →+ (∀ a, S a) := AddMonoidHom.pi D.cor
def resAll : (∀ a, S a) →+ T where
  toFun x := ∑ a, D.res a (x a)
  map_zero' := by simp
  map_add' := by intros; simp [sum_add_distrib]

include D in
theorem low (four : ∀ a (x : S a), (4:ℕ) • x = 0) : LowTrace (U := T) n :=
  ⟨_,_,D.normAll,D.resAll,fun x => funext (fun a => four a (x a)),D.sum⟩

open Norm Height
variable {m : ℕ} {X : Cube (m+2) → Type} [∀ a, AddCommGroup (X a)]
  (E : Components X T)

theorem three (rest : ∀ a, ¬ special a → ∀ x : X a, (2:ℕ) • x = 0)
    (t : T) :
    (2:ℕ) • ((2^(m+2) : ℕ) • t) =
      (2:ℕ) • (E.res (headChar m 1 0) (E.cor _ t) +
        E.res (headChar m 0 1) (E.cor _ t) + E.res (headChar m 1 1) (E.cor _ t)) := by
  classical
  obtain ⟨h₁,h₂,h₃⟩ := different (m:=m)
  let f := fun a => (2:ℕ) • E.res a (E.cor a t)
  let s := ({headChar m 1 0,headChar m 0 1,headChar m 1 1} : Finset (Cube (m+2)))
  have h : ∑ a ∈ s, f a = ∑ a, f a := by
    apply sum_subset (subset_univ _)
    intro a _ ha
    have hn : ¬ special a := fun h => ha (by simpa [s] using special_cases a h)
    unfold f
    rw [← map_nsmul,rest a hn,map_zero]
  rw [← E.sum,smul_sum,← h]
  unfold s
  rw [sum_insert (by simp [h₁,h₂]),sum_insert (by simp [h₃]),sum_singleton]
  simp only [f,smul_add,add_assoc]

end Components
end
#print axioms Components.low
#print axioms Components.three
end Seven.Tower
