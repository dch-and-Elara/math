import Tower.CTCharacters
import Tower.CurveConsequences

namespace Seven.Tower.CT
open Seven.Tower.Norm Seven.Tower.Jacobian Seven.Tower.RationalSites Seven.Characters
noncomputable section

variable {S : Sites} (C : Coeff S)

/-- Functoriality of the principal polarizations for a geometric column
of integral multiplications and the transposed row. The maps range
over equivariant homomorphisms and the product is polarized factorwise. -/
structure QuadraticLaw (χ : S.G → Bool) where
  p : Form C.Classes
  q : Form (C.twist χ).Classes
  u : Form (C.induced χ).Classes
  plus : ∀ (i : C.Hom (C.induced χ)) (t : (C.induced χ).Hom C) (a b : ℤ),
    (∀ x, i.f x = (a • x,b • x)) →
    (∀ y, t.f y = a • y.1 + b • y.2) →
    ∀ x y, u.b (i.push x) y = p.b x (t.push y)
  minus : ∀ (i : (C.twist χ).Hom (C.induced χ)) (t : (C.induced χ).Hom (C.twist χ)) (a b : ℤ),
    (∀ x, i.f x = (a • x,b • x)) →
    (∀ y, t.f y = a • y.1 + b • y.2) →
    ∀ x y, u.b (i.push x) y = q.b x (t.push y)

def QuadraticLaw.pairings {χ : S.G → Bool} (P : QuadraticLaw C χ)
    (a : Finite C.Classes) (b : Finite (C.twist χ).Classes)
    (u : Finite (C.induced χ).Classes) : Pairings (C.quadratic χ) := by
  refine toPairings _ P.p P.q P.u ?_ ?_ a b u
  · apply P.plus (C.diagonal χ) (C.trace χ) 1 1
    · intro x; rw [one_smul]; rfl
    · intro y; rw [one_smul,one_smul]; rfl
  · apply P.minus (C.antiDiagonal χ) (C.antiTrace χ) 1 (-1)
    · intro x; rw [one_smul,neg_smul,one_smul]; rfl
    · intro y; rw [one_smul,neg_smul,one_smul,← sub_eq_add_neg]; rfl

structure CubeLaw {n : ℕ} (χ : S.G → Cube n) where
  u : Form (C.weil χ).Classes
  p : ∀ a, Form (C.line χ a).Classes
  dual : ∀ a (i : (C.line χ a).Hom (C.weil χ)) (t : (C.weil χ).Hom (C.line χ a))
      (r : Cube n → ℤ),
    (∀ x j, i.f x j = r j • x) →
    (∀ y, t.f y = ∑ j, r j • y j) →
    ∀ x y, u.b (i.push x) y = (p a).b x (t.push y)

theorem atTop {D : Primes.Data} {m : ℕ}
    (P : CubeLaw geometric (signature D (m+2))) : Curves.CT D m := by
  intro h k
  refine ⟨⟨P.u.b,P.u.nd k,fun a => (P.p a).b,fun a => (P.p a).alt,
    fun a => (P.p a).nd (h a),?_⟩⟩
  intro a x y
  exact (P.dual a (geometric.restriction _ a) (geometric.corestriction _ a)
    (entry a) (fun _ _ => rfl) (fun _ => rfl) x y).symm

end
#print axioms QuadraticLaw.pairings
#print axioms atTop
end Seven.Tower.CT
