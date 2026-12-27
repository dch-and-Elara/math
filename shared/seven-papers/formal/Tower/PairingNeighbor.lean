import Tower.PairingPicard
import Tower.GeometricPoints

namespace Seven.Tower.Pairing
open Polynomial Seven.Tower.Norm Seven.Tower.RationalSites Seven.Tower.Primes.Data
noncomputable section

namespace NeighborPicard

variable (d : ℚ) [NeZero d]

abbrev Coordinate (K : Type) [Field K] [Algebra ℚ K] := Neighbor (algebraMap ℚ K d)

instance coordinateDomain (K : Type) [Field K] [Algebra ℚ K] : IsDomain (Coordinate d K) := by
  let : NeZero (algebraMap ℚ K d) := ⟨fun e => NeZero.ne d ((algebraMap ℚ K).injective
    (e.trans (map_zero _).symm))⟩
  exact neighborDomain _

abbrev Pic (K : Type) [Field K] [Algebra ℚ K] := Additive (ClassGroup (Coordinate d K))

variable {K E F : Type} [Field K] [Algebra ℚ K] [Field E] [Algebra ℚ E] [Field F] [Algebra ℚ F]

omit [NeZero d] in
private theorem polynomial_map (f : K →ₐ[ℚ] E) :
    (neighborPolynomial (algebraMap ℚ K d)).map f.toRingHom =
      neighborPolynomial (algebraMap ℚ E d) := by
  simp [neighborPolynomial]

def baseChange (f : K →ₐ[ℚ] E) : Coordinate d K →+* Coordinate d E where
  toFun x := ⟨x.re.map f.toRingHom,x.im.map f.toRingHom⟩
  map_zero' := by ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact Polynomial.map_one f.toRingHom
    · exact Polynomial.map_zero f.toRingHom
  map_add' := by intros; ext <;> simp
  map_mul' := by
    intro x y
    apply QuadraticAlgebra.ext
    · simp [QuadraticAlgebra.re_mul]
      exact Or.inl (Or.inl (by simpa using polynomial_map d f))
    · simp [QuadraticAlgebra.im_mul]

omit [NeZero d] in
theorem injective (f : K →ₐ[ℚ] E) : Function.Injective (baseChange d f) := by
  intro x y h
  apply QuadraticAlgebra.ext
  · exact Polynomial.map_injective f.toRingHom f.injective (congrArg QuadraticAlgebra.re h)
  · exact Polynomial.map_injective f.toRingHom f.injective (congrArg QuadraticAlgebra.im h)

omit [NeZero d] in
theorem baseChange_graph (f : K →ₐ[ℚ] E) (U H : K[X]) :
    (curveGraph (algebraMap ℚ K d) U H).map (baseChange d f) =
      curveGraph (algebraMap ℚ E d) (U.map f.toRingHom) (H.map f.toRingHom) := by
  have hC (p : K[X]) : baseChange d f (coordC (algebraMap ℚ K d) p) =
      coordC (algebraMap ℚ E d) (p.map f.toRingHom) := by
    apply QuadraticAlgebra.ext
    · rfl
    · exact Polynomial.map_zero f.toRingHom
  have hY : baseChange d f (coordY (algebraMap ℚ K d)) = coordY (algebraMap ℚ E d) := by
    apply QuadraticAlgebra.ext
    · exact Polynomial.map_zero f.toRingHom
    · exact Polynomial.map_one f.toRingHom
  simp only [curveGraph,graphIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
    map_sub,hC,hY]

def send (f : K →ₐ[ℚ] E) : Pic d K →+ Pic d E :=
  (ClassGroup.map (baseChange d f) (injective d f)).toAdditive

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
theorem send_id (x : Pic d K) : send d (AlgHom.id ℚ K) x = x := by
  have h : baseChange d (AlgHom.id ℚ K) = RingHom.id _ := by
    apply RingHom.ext
    intro z
    apply QuadraticAlgebra.ext <;> simp [baseChange]
  unfold send
  simp only [h]
  exact ClassGroup.map_id x.toMul

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
theorem send_comp (f : K →ₐ[ℚ] E) (g : E →ₐ[ℚ] F) (x : Pic d K) :
    send d g (send d f x) = send d (g.comp f) x := by
  have he : baseChange d (g.comp f) = (baseChange d g).comp (baseChange d f) := by
    apply RingHom.ext
    intro z
    apply QuadraticAlgebra.ext <;> simp [baseChange,Polynomial.map_map] <;> rfl
  unfold send
  simp only [he]
  exact ClassGroup.map_map (baseChange d f) (injective d f) (baseChange d g) (injective d g) x.toMul

/-- The coefficient system uses the class groups of the explicit neighbour
coordinate ring, both over the global and over each local closure. -/
def geometric : Coeff rational where
  M := Pic d L
  ab := inferInstance
  act σ := send d (σ : Absolute).toAlgHom
  L v := Pic d (Jacobian.Lᵥ v)
  abv _ := inferInstance
  embed v := send d (Jacobian.incl v)
  localAct v τ := send d ((Jacobian.gal v τ).restrictScalars ℚ).toAlgHom

theorem action (σ τ : Absolute) (x : (geometric d).M) :
    (geometric d).act (σ*τ) x = (geometric d).act σ ((geometric d).act τ x) :=
  (send_comp d τ.toAlgHom σ.toAlgHom x).symm

theorem action_one (x : (geometric d).M) : (geometric d).act 1 x = x :=
  send_id d x

theorem embed_equivariant (v : Place) (τ : Field.absoluteGaloisGroup (completion v))
    (x : (geometric d).M) :
    (geometric d).embed v ((geometric d).act (rational.res v τ) x) =
      (geometric d).localAct v τ ((geometric d).embed v x) := by
  change Pic d L at x
  let σ : Absolute := rational.res v τ
  let τ' := (Jacobian.gal v τ).restrictScalars ℚ
  have h : (Jacobian.incl v).comp σ.toAlgHom = τ'.toAlgHom.comp (Jacobian.incl v) :=
    AlgHom.ext (Jacobian.commutes v τ)
  change send d (Jacobian.incl v) (send d σ.toAlgHom x) =
    send d τ'.toAlgHom (send d (Jacobian.incl v) x)
  rw [send_comp,send_comp,h]

end NeighborPicard

#print axioms NeighborPicard.action
#print axioms NeighborPicard.baseChange_graph
#print axioms NeighborPicard.action_one
#print axioms NeighborPicard.embed_equivariant
end
end Seven.Tower.Pairing
