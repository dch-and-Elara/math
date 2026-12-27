import Tower.AffinePicard
import Tower.AbsoluteTwist

namespace Seven.Tower.Jacobian
open Seven.Tower.Norm Seven.Tower.RationalSites Primes.Data
noncomputable section

abbrev Lᵥ (v : Place) := AlgebraicClosure (completion v)

def incl (v : Place) : L →ₐ[ℚ] Lᵥ v := IsAlgClosed.lift

def gal (v : Place) (τ : Field.absoluteGaloisGroup (completion v)) :
    Gal(Lᵥ v/completion v) := τ

theorem commutes (v : Place) (τ : Field.absoluteGaloisGroup (completion v)) (x : L) :
    incl v ((rational.res v τ : Absolute) x) = gal v τ (incl v x) := by
  let _ : Algebra L (Lᵥ v) := (incl v).toAlgebra
  have h := AlgEquiv.restrictNormal_commutes (E:=L) ((gal v τ).restrictScalars ℚ) x
  exact h

def geometric : Coeff rational where
  M := Pic L
  ab := inferInstance
  act σ := send (σ : Absolute).toRingEquiv.toRingHom
  L v := Pic (Lᵥ v)
  abv _ := inferInstance
  embed v := send (incl v).toRingHom
  localAct v τ := send (gal v τ).toRingEquiv.toRingHom

theorem action (σ τ : Absolute) (x : geometric.M) :
    geometric.act (σ*τ) x = geometric.act σ (geometric.act τ x) :=
  (comp τ.toRingEquiv.toRingHom σ.toRingEquiv.toRingHom x).symm

theorem embed_equivariant (v : Place) (τ : Field.absoluteGaloisGroup (completion v))
    (x : geometric.M) :
    geometric.embed v (geometric.act (rational.res v τ) x) =
      geometric.localAct v τ (geometric.embed v x) := by
  change Pic L at x
  let σ : Absolute := rational.res v τ
  have e : (incl v).toRingHom.comp σ.toRingEquiv.toRingHom =
      (gal v τ).toRingEquiv.toRingHom.comp (incl v).toRingHom :=
    RingHom.ext (commutes v τ)
  change send (incl v).toRingHom (send σ.toRingEquiv.toRingHom x) =
    send (gal v τ).toRingEquiv.toRingHom (send (incl v).toRingHom x)
  rw [comp,comp,e]

end
#print axioms action
#print axioms embed_equivariant
end Seven.Tower.Jacobian
