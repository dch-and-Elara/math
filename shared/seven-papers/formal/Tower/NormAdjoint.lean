import Tower.NormMaps
import Tower.NormPair

namespace Seven.Tower.Norm
noncomputable section
variable {A B U : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup U]

/-- The two individual restriction/corestriction adjunctions.
Pairings are written as characters (exponentials of Q/Z-valued pairings). -/
structure Pairings (Q : Maps A B U) where
  a : A →+ AddChar A ℂ
  b : B →+ AddChar B ℂ
  u : U →+ AddChar U ℂ
  ndA : Function.Injective a
  ndB : Function.Injective b
  ndU : Function.Injective u
  adjA : ∀ y x, a (Q.n y) x = u y (Q.i x)
  adjB : ∀ y x, b (Q.m y) x = u y (Q.j x)

namespace Pairings
variable {Q : Maps A B U} (P : Pairings Q)

def sum : (A × B) →+ AddChar (A × B) ℂ where
  toFun x := (P.a x.1).compAddMonoidHom (AddMonoidHom.fst A B) +
    (P.b x.2).compAddMonoidHom (AddMonoidHom.snd A B)
  map_zero' := by ext x; simp
  map_add' := by
    intro x y
    ext z
    simp
    ring

theorem sum_inj : Function.Injective P.sum := by
  intro x y h
  apply Prod.ext
  · apply P.ndA
    ext z
    simpa [sum] using DFunLike.congr_fun h (z,0)
  · apply P.ndB
    ext z
    simpa [sum] using DFunLike.congr_fun h (0,z)

def perfect {G : Type} [AddCommGroup G] [Finite G] (q : G →+ AddChar G ℂ)
    (h : Function.Injective q) : G ≃+ AddChar G ℂ := by
  let _ := Fintype.ofFinite G
  exact AddEquiv.ofBijective q ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨h,AddChar.card_eq.symm⟩)

def dual [Finite A] [Finite B] [Finite U] (P : Pairings Q) : Duality Q.N Q.R where
  lower := perfect P.sum P.sum_inj
  upper := perfect P.u P.ndU
  adjoint := by
    intro y x
    change P.a (Q.n y) x.1 * P.b (Q.m y) x.2 = P.u y (Q.i x.1 + Q.j x.2)
    rw [P.adjA,P.adjB,AddChar.map_add_eq_mul]

end Pairings
end
#print axioms Pairings.dual
end Seven.Tower.Norm
