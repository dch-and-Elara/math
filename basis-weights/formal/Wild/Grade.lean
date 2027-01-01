import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
namespace Wild.Grading
open MvPolynomial Module
variable {k G : Type*} [Field k] [AddCommGroup G]

abbrev P (k G : Type*) [Field k] := MvPolynomial G k
abbrev Q (k G : Type*) [Field k] := FractionRing (P k G)
abbrev emb (k G : Type*) [Field k] := algebraMap (P k G) (Q k G)
abbrev H (a : P k G) (g : G) := IsWeightedHomogeneous (fun x : G => x) a g
def deg (x : Q k G) (g : G) :=
  ∃ a b : P k G, H a g ∧ H b 0 ∧ b ≠ 0 ∧ x * emb k G b = emb k G a

theorem inj : Function.Injective (emb k G) := IsFractionRing.injective _ _
theorem nz {a : P k G} (ha : a ≠ 0) : emb k G a ≠ 0 := (map_ne_zero_iff _ inj).mpr ha
theorem ofPoly {a : P k G} {g : G} (ha : H a g) : deg (emb k G a) g :=
  ⟨a,1,ha,isWeightedHomogeneous_one _ _,one_ne_zero,by simp⟩
variable {x y : Q k G} {g h : G}

theorem deg.add (hx : deg x g) (hy : deg y g) : deg (x+y) g := by
  obtain ⟨a,b,ha,hb,hb',he⟩ := hx
  obtain ⟨c,d,hc,hd,hd',hf⟩ := hy
  refine ⟨a*d+c*b,b*d,?_,?_,mul_ne_zero hb' hd',?_⟩
  · simpa using (ha.mul hd).add (hc.mul hb)
  · simpa using hb.mul hd
  · rw [map_mul, map_add, map_mul, map_mul, add_mul, ← mul_assoc, he,
      mul_comm (emb k G b), ← mul_assoc y, hf]

theorem deg.mul (hx : deg x g) (hy : deg y h) : deg (x*y) (g+h) := by
  obtain ⟨a,b,ha,hb,hb',he⟩ := hx
  obtain ⟨c,d,hc,hd,hd',hf⟩ := hy
  exact ⟨a*c,b*d,ha.mul hc,by simpa using hb.mul hd,mul_ne_zero hb' hd',
    by rw [map_mul,map_mul,mul_mul_mul_comm,he,hf]⟩

def base (k G : Type*) [Field k] [AddCommGroup G] : Subfield (Q k G) where
  carrier := {x | deg x 0}
  zero_mem' := by simpa using ofPoly (isWeightedHomogeneous_zero k (fun x:G => x) 0)
  one_mem' := by simpa using ofPoly (isWeightedHomogeneous_one k (fun x:G => x))
  add_mem' := deg.add
  mul_mem' := fun hx hy => by simpa using deg.mul hx hy
  neg_mem' := by
    rintro x ⟨a,b,ha,hb,hb',he⟩
    exact ⟨-a,b,ha.neg,hb,hb',by rw [neg_mul,he,map_neg]⟩
  inv_mem' := by
    rintro x ⟨a,b,ha,hb,hb',he⟩
    by_cases hx : x = 0
    · subst x; simp only [inv_zero, Set.mem_setOf_eq]
      simpa using ofPoly (isWeightedHomogeneous_zero k (fun x:G => x) 0)
    have ha' : a ≠ 0 := fun e => (mul_ne_zero hx (nz hb')) (by rw [he,e,map_zero])
    exact ⟨b,a,hb,ha,ha',by rw [← he,inv_mul_cancel_left₀ hx]⟩

def constants (k G : Type*) [Field k] [AddCommGroup G] : k →+* base k G :=
  ((emb k G).comp C).codRestrict (base k G) (fun a =>
    ofPoly (isWeightedHomogeneous_C (fun x:G => x) a))

def symbol (k : Type*) [Field k] (g : G) : Q k G := emb k G (X g)
theorem symbol_ne (k : Type*) [Field k] (g : G) : symbol k g ≠ 0 := nz (X_ne_zero g)
theorem symbol_deg (k : Type*) [Field k] (g : G) : deg (symbol k g) g :=
  ofPoly (isWeightedHomogeneous_X k (fun x:G => x) g)

theorem factor (hx : deg x g) : ∃ a : base k G, x = a • symbol k g := by
  have h1 : x * symbol k (-g) ∈ base k G := by
    change deg _ 0; simpa using hx.mul (symbol_deg k (-g))
  have h2 : symbol k g * symbol k (-g) ∈ base k G := by
    change deg _ 0; simpa using (symbol_deg k g).mul (symbol_deg k (-g))
  refine ⟨⟨x * symbol k (-g),h1⟩ / ⟨symbol k g * symbol k (-g),h2⟩,?_⟩
  change x = ((x * symbol k (-g))/(symbol k g * symbol k (-g))) * symbol k g
  rw [mul_div_mul_right _ _ (symbol_ne k _), div_mul_cancel₀ _ (symbol_ne k _)]

end Wild.Grading
