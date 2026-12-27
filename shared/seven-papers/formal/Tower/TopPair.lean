import Tower.Combined
import Mathlib.GroupTheory.OrderOfElement
namespace Seven.Tower.TopPair
open Height
noncomputable section

variable {P : Type} [AddCommGroup P]

/-- Identification of the subgroup killed by 2 in the value group. -/
structure BinaryValues (P : Type) [AddCommGroup P] where
  inc : Bit →+ P
  inj : Function.Injective inc
  hit : ∀ t, t+t=0 → ∃ x, inc x = t

namespace BinaryValues
variable (U : BinaryValues P)

theorem nsmul (x : ZMod 4) (b : Bit) :
    x.val • U.inc b = U.inc (reduce4 x * b) := by
  rw [← map_nsmul,nsmul_eq_mul]
  have h : (x.val:Bit) = reduce4 x := by fin_cases x <;> decide
  rw [h]

def evaluation {T : Type} [AddCommGroup T] (labels : V →+ T) (target : T →+ T →+ P)
    (v : V) : {f : T →+ Bit // ∀ t, U.inc (f t) = target (labels v) t} := by
  have h (t : T) : ∃ x, U.inc x = target (labels v) t := by
    apply U.hit
    rw [← AddMonoidHom.add_apply,← map_add,← map_add]
    have hv : v+v = 0 := by
      obtain ⟨a,b,c⟩ := v
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    rw [hv,map_zero,map_zero,AddMonoidHom.zero_apply]
  choose f hf using h
  exact ⟨⟨⟨f,U.inj (by rw [hf,map_zero,map_zero])⟩,
    fun x y => U.inj (by change U.inc (f (x+y)) = U.inc (f x+f y);rw [hf,map_add U.inc,hf,hf,map_add])⟩,hf⟩

theorem evaluation_eq {T : Type} [AddCommGroup T] (labels : V →+ T)
    (target : T →+ T →+ P) (v : V) (t : T) :
    U.inc ((U.evaluation labels target v).val t) = target (labels v) t := by
  exact (U.evaluation labels target v).property t

end BinaryValues

structure Alternating (P : Type) [AddCommGroup P] where
  pair : Plane →+ Plane →+ P
  alt : ∀ x, pair x x = 0
  nd : ∀ x, (∀ y, pair x y = 0) → x = 0

def e : Plane := (1,0)
def f : Plane := (0,1)

lemma expand (v : Plane) : v = v.1.val • e + v.2.val • f := by
  obtain ⟨a,b⟩ := v
  ext <;> simp [e,f,nsmul_eq_mul]

variable (U : BinaryValues P) (A : Alternating P)
lemma right (x y : Plane) : A.pair x y =
    y.1.val • A.pair x e + y.2.val • A.pair x f := by
  conv => lhs; rw [expand y]
  rw [map_add,map_nsmul,map_nsmul]

lemma off : A.pair (e+e) f = U.inc 1 := by
  have h : A.pair (e+e) f + A.pair (e+e) f = 0 := by
    rw [← AddMonoidHom.add_apply,← map_add,show (e+e)+(e+e)=0 by decide,
      map_zero,AddMonoidHom.zero_apply]
  obtain ⟨b,hb⟩ := U.hit _ h
  rcases Seven.Characters.bit_cases b with rfl|rfl
  · rw [map_zero] at hb
    have z : e+e = 0 := by
      apply A.nd
      intro y
      rw [right A,← hb,map_add,AddMonoidHom.add_apply,A.alt,zero_add,smul_zero,smul_zero,zero_add]
    exact (show e+e ≠ 0 by decide) z |>.elim
  · exact hb.symm

lemma reverse : A.pair (f+f) e = U.inc 1 := by
  have h := A.alt (e+f)
  simp only [map_add,AddMonoidHom.add_apply,A.alt,add_zero,zero_add] at h
  have z : A.pair (e+e) f + A.pair (f+f) e = 0 := by
    simp only [map_add,AddMonoidHom.add_apply]
    rw [add_comm (A.pair f e)] at h
    rw [add_add_add_comm,h,zero_add]
  rw [off U A] at z
  have h2 : U.inc 1 + U.inc 1 = 0 := by rw [← map_add,show (1:Bit)+1 = 0 by decide,map_zero]
  exact add_left_cancel (z.trans h2.symm)

#print axioms off
end
end Seven.Tower.TopPair
