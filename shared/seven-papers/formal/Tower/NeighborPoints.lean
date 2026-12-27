import Tower.PairingPicard
import Tower.AmbientCohomology

namespace Seven.Tower.RicNeighbor
open Polynomial Seven.Tower.Norm Seven.Tower.RationalSites Primes.Data
open Seven.Tower.Jacobian (Lᵥ incl gal commutes)
noncomputable section

abbrev Coord (K : Type) [Field K] := Pairing.Neighbor (1:K)
variable {K E H : Type} [Field K] [Field E] [Field H]

def baseChange (f : K →+* E) : Coord K →+* Coord E where
  toFun x := ⟨x.re.map f,x.im.map f⟩
  map_zero' := by ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact Polynomial.map_one f
    · exact Polynomial.map_zero f
  map_add' := by intros; ext <;> simp
  map_mul' := by
    intro x y
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;>
      simp [Pairing.neighborPolynomial,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

lemma injective (f : K →+* E) : Function.Injective (baseChange f) := by
  intro x y h
  apply QuadraticAlgebra.ext
  · exact Polynomial.map_injective f f.injective (congrArg QuadraticAlgebra.re h)
  · exact Polynomial.map_injective f f.injective (congrArg QuadraticAlgebra.im h)

/-- With the unique point at infinity as origin, use the ideal class
group of the affine open for geometric degree-zero divisor classes. -/
abbrev Pic (K : Type) [Field K] := Additive (ClassGroup (Coord K))

def send (f : K →+* E) : Pic K →+ Pic E :=
  (ClassGroup.map (baseChange f) (injective f)).toAdditive

theorem id (x : Pic K) : send (RingHom.id K) x = x := by
  have he : baseChange (RingHom.id K) = RingHom.id _ := by
    apply RingHom.ext
    intro z
    ext <;> simp [baseChange]
  unfold send
  simp only [he]
  exact ClassGroup.map_id _

theorem comp (f : K →+* E) (g : E →+* H) (x : Pic K) :
    send g (send f x) = send (g.comp f) x := by
  have he : baseChange (g.comp f) = (baseChange g).comp (baseChange f) := by
    apply RingHom.ext
    intro z
    ext <;> simp [baseChange,Polynomial.map_map]
  unfold send
  simp only [he]
  exact ClassGroup.map_map (baseChange f) (injective f) (baseChange g) (injective g) x.toMul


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


theorem twisted_compatible (d : ℚ) : Ambient.Compatible (twisted geometric d) := by
  intro v g x
  change geometric.embed v
    ((if character d (rational.res v g) then -geometric.act (rational.res v g)
      else geometric.act (rational.res v g)) x) =
    (if character d (rational.res v g) then -geometric.localAct v g
      else geometric.localAct v g) (geometric.embed v x)
  split
  · exact (map_neg (geometric.embed v) (geometric.act (rational.res v g) x)).trans
      (congrArg Neg.neg (embed_equivariant v g x))
  · exact embed_equivariant v g x

end
#print axioms twisted_compatible
end Seven.Tower.RicNeighbor
