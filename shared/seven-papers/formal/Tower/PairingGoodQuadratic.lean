import Tower.PairingLocalEmbedding
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! The actual local roots at the odd exterior primes. A nonsplit
quadratic extension is selected by the right local root. -/
namespace Seven.Tower.Pairing
open RationalSites Polynomial
open scoped QuadraticAlgebra
noncomputable section

def intQuadToPadic {p : ℕ} [Fact p.Prime] (d : ℤ_[p]) :
    QuadraticAlgebra ℤ_[p] d 0 →+* QuadraticAlgebra ℚ_[p] (d : ℚ_[p]) 0 where
  toFun x := ⟨(x.re : ℚ_[p]),(x.im : ℚ_[p])⟩
  map_zero' := by ext <;> rfl
  map_one' := by ext <;> rfl
  map_add' := by intros; ext <;> rfl
  map_mul' := by
    intros
    ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,PadicInt.coe_add,PadicInt.coe_mul]

namespace PairSeed
variable {p : ℕ} [hp : Fact p.Prime]

def outsideTwist (s : PairSeed) (ho : ¬ p ∣ s.supportProduct) : ℤ_[p]ˣ :=
  Classical.choose (s.outside_units ho).1

theorem outsideTwist_eq (s : PairSeed) (ho : ¬ p ∣ s.supportProduct) :
    ((s.outsideTwist ho : ℤ_[p]) : ℚ_[p]) = algebraMap ℚ ℚ_[p] s.twist :=
  Classical.choose_spec (s.outside_units ho).1

theorem outsideTwist_map (s : PairSeed) (ho : ¬ p ∣ s.supportProduct) (E : Type*)
    [Field E] [Algebra ℚ E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] E]
    [IsScalarTower ℚ ℚ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E] :
    algebraMap ℤ_[p] E (s.outsideTwist ho : ℤ_[p]) = algebraMap ℚ E s.twist := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p],IsScalarTower.algebraMap_apply ℚ ℚ_[p]]
  exact congrArg (algebraMap ℚ_[p] E) (s.outsideTwist_eq ho)

/-- Concrete inputs for the unramified quadratic field construction.
`ratio` selects the sign that identifies the left root with its actual
local embedding, rather than an unspecified conjugate. -/
structure GoodQuadratic (s : PairSeed) (p : ℕ) [hp : Fact p.Prime] where
  rightUnit : ℤ_[p]ˣ
  right_eq : ((rightUnit : ℤ_[p]) : ℚ_[p]) = algebraMap ℚ ℚ_[p] s.b
  right_nonsquare : ¬ IsSquare ((rightUnit : ℤ_[p]) : ℚ_[p])
  residue_nonsquare : ¬ IsSquare (PadicInt.toZMod (rightUnit : ℤ_[p]))
  ratio : ℚ_[p]
  ratio_sq : ratio^2 * ((rightUnit : ℤ_[p]) : ℚ_[p]) = algebraMap ℚ ℚ_[p] s.a
  rootCompare : s.localA (finitePlace p hp.out) =
    algebraMap (completion (finitePlace p hp.out)) _ ratio * s.localB (finitePlace p hp.out)

theorem outside_quadratic (s : PairSeed) (ho : ¬ p ∣ s.supportProduct)
    (hs : ¬ s.SplitAt (finitePlace p hp.out)) : Nonempty (s.GoodQuadratic p) := by
  let v := finitePlace p hp.out
  let i := algebraMap (completion v) (LocalClosure v)
  obtain ⟨_,⟨a,ha⟩,⟨b,hb⟩,_⟩ := s.outside_units ho
  have na : ¬ IsSquare ((a : ℤ_[p]) : ℚ_[p]) := fun h =>
    hs (Or.inl (local_square_character v s.a (ha ▸ h)))
  have nb : ¬ IsSquare ((b : ℤ_[p]) : ℚ_[p]) := fun h =>
    hs (Or.inr (local_square_character v s.b (hb ▸ h)))
  have nred : ¬ IsSquare (PadicInt.toZMod (b : ℤ_[p])) := by
    intro h
    have nz := (b.isUnit.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).ne_zero
    exact nb (square_unit (n:=0) (residue_digit (b : ℤ_[p]) rfl nz) h (s.outside_odd ho))
  have hprod := ((units_split_or_product_square p (s.outside_odd ho) a b).resolve_left na).resolve_left nb
  obtain ⟨r,hr⟩ := hprod
  let f : ℚ_[p] := r / ((b : ℤ_[p]) : ℚ_[p])
  have hb0 : ((b : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr b.ne_zero
  have hf : f^2 * ((b : ℤ_[p]) : ℚ_[p]) = algebraMap ℚ ℚ_[p] s.a := by
    dsimp [f]
    rw [div_pow,pow_two r,← hr,← ha]
    field_simp
  let fK : completion v := f
  let bK : completion v := ((b : ℤ_[p]) : ℚ_[p])
  have hbK : bK = algebraMap ℚ (completion v) s.b := hb
  have hfK : fK^2*bK = algebraMap ℚ (completion v) s.a := hf
  have hb' : (s.localB v)^2 = i bK := by
    rw [hbK]
    exact s.localB_root v
  have hcompare : (s.localA v)^2 = (i fK*s.localB v)^2 := by
    rw [s.localA_square,mul_pow,← map_pow,hb',← map_mul,hfK]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcompare with h|h
  · exact ⟨⟨b,hb,nb,nred,f,hf,h⟩⟩
  · refine ⟨⟨b,hb,nb,nred,-f,by simpa using hf,?_⟩⟩
    change s.localA v = i (-fK)*s.localB v
    rwa [map_neg,neg_mul]

namespace GoodQuadratic

variable {s : PairSeed} (T : s.GoodQuadratic p)

abbrev radicand : ℤ_[p] := (T.rightUnit : ℤ_[p])
abbrev Quad := QuadraticAlgebra ℚ_[p] (T.radicand : ℚ_[p]) 0
abbrev IntQuad := QuadraticAlgebra ℤ_[p] T.radicand 0

theorem residue_irreducible : Irreducible
    (Polynomial.X^2-Polynomial.C (PadicInt.toZMod T.radicand) : (ZMod p)[X]) := by
  have hd : (Polynomial.X^2-Polynomial.C (PadicInt.toZMod T.radicand) : (ZMod p)[X]).natDegree = 2 := by
    compute_degree!
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
  intro r h
  apply T.residue_nonsquare
  have he : r^2 - PadicInt.toZMod T.radicand = 0 := by simpa [Polynomial.IsRoot] using h
  exact ⟨r,(sub_eq_zero.mp he).symm.trans (pow_two r)⟩

instance quadraticFieldCondition : Fact (∀ r : ℚ_[p], r^2 ≠ (T.radicand : ℚ_[p]) + 0*r) :=
  ⟨fun x h => T.right_nonsquare ⟨x,by simpa [pow_two] using h.symm⟩⟩

def rightRoot : T.Quad := ω
def leftRoot : T.Quad := algebraMap ℚ_[p] T.Quad T.ratio * ω

theorem right_square : T.rightRoot^2 = algebraMap ℚ T.Quad s.b := by
  rw [rightRoot,pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero,
    IsScalarTower.algebraMap_apply ℚ ℚ_[p],← T.right_eq]

theorem left_square : T.leftRoot^2 = algebraMap ℚ T.Quad s.a := by
  rw [leftRoot,mul_pow,← map_pow,← rightRoot,T.right_square,
    IsScalarTower.algebraMap_apply ℚ ℚ_[p],← T.right_eq,← map_mul,T.ratio_sq,
    ← IsScalarTower.algebraMap_apply ℚ ℚ_[p]]

theorem right_star : star T.rightRoot = -T.rightRoot := by
  ext <;> simp [rightRoot]

theorem left_star : star T.leftRoot = -T.leftRoot := by
  ext <;> simp [leftRoot,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

def conjugation : T.Quad ≃ₐ[ℚ] T.Quad := QuadraticAlgebra.starAlgEquiv.restrictScalars ℚ

theorem conjugation_left : T.conjugation T.leftRoot = -T.leftRoot := T.left_star

theorem conjugation_right : T.conjugation T.rightRoot = -T.rightRoot := T.right_star

theorem embedding_square : (s.localB (finitePlace p hp.out))^2 =
    algebraMap (completion (finitePlace p hp.out)) _ (T.radicand : ℚ_[p]) := by
  rw [T.right_eq]
  exact s.localB_root _

local instance quadraticCompletionAlgebra : Algebra (completion (finitePlace p hp.out)) T.Quad := by
  change Algebra ℚ_[p] T.Quad
  infer_instance

def embedding : T.Quad →ₐ[completion (finitePlace p hp.out)] LocalClosure (finitePlace p hp.out) :=
  quadraticRootMap _ T.embedding_square

theorem embedding_right : T.embedding T.rightRoot = s.localB (finitePlace p hp.out) :=
  quadraticRootMap_omega _ _

theorem embedding_left : T.embedding T.leftRoot = s.localA (finitePlace p hp.out) := by
  have h : T.embedding (algebraMap ℚ_[p] T.Quad T.ratio) =
      algebraMap (completion (finitePlace p hp.out)) _ T.ratio := T.embedding.commutes _
  rw [leftRoot,map_mul,h,← rightRoot,T.embedding_right,T.rootCompare]

theorem embedding_action (g : LocalGalois (finitePlace p hp.out)) (x : T.Quad) :
    Jacobian.gal (finitePlace p hp.out) g (T.embedding x) =
      T.embedding (if (s.localBits (finitePlace p hp.out) g).2 then star x else x) :=
  quadraticRootMap_gal _ _ _ _ (s.localB_action _ g) x

def rationalEmbedding : T.Quad →ₐ[ℚ] LocalClosure (finitePlace p hp.out) :=
  T.embedding.toRingHom.toRatAlgHom

theorem rationalEmbedding_scalar (x : ℚ_[p]) : T.rationalEmbedding (algebraMap ℚ_[p] T.Quad x) =
    algebraMap (completion (finitePlace p hp.out)) _ x := T.embedding.commutes _

theorem rationalEmbedding_left : T.rationalEmbedding T.leftRoot = s.localA (finitePlace p hp.out) :=
  T.embedding_left

theorem rationalEmbedding_right : T.rationalEmbedding T.rightRoot = s.localB (finitePlace p hp.out) :=
  T.embedding_right

theorem rationalEmbedding_action (g : LocalGalois (finitePlace p hp.out)) (x : T.Quad) :
    Jacobian.gal (finitePlace p hp.out) g (T.rationalEmbedding x) =
      T.rationalEmbedding (if (s.localBits (finitePlace p hp.out) g).2 then star x else x) :=
  T.embedding_action g x

def intToField : T.IntQuad →+* T.Quad := intQuadToPadic T.radicand

theorem intToField_injective : Function.Injective T.intToField := by
  intro x y h
  exact QuadraticAlgebra.ext (Subtype.coe_injective (congrArg QuadraticAlgebra.re h))
    (Subtype.coe_injective (congrArg QuadraticAlgebra.im h))

def intEmbedding : T.IntQuad →+* LocalClosure (finitePlace p hp.out) :=
  T.embedding.toRingHom.comp T.intToField

theorem intEmbedding_injective : Function.Injective T.intEmbedding :=
  T.embedding.injective.comp T.intToField_injective

theorem intEmbedding_scalar (x : ℤ_[p]) : T.intEmbedding (algebraMap ℤ_[p] _ x) =
    algebraMap (completion (finitePlace p hp.out)) _ (x : ℚ_[p]) := by
  let y : completion (finitePlace p hp.out) := (x : ℚ_[p])
  have h : T.intToField (algebraMap ℤ_[p] T.IntQuad x) =
      algebraMap (completion (finitePlace p hp.out)) T.Quad y := by ext <;> rfl
  change T.embedding (T.intToField (algebraMap ℤ_[p] _ x)) = algebraMap _ _ y
  rw [h,T.embedding.commutes]

theorem intEmbedding_action (g : LocalGalois (finitePlace p hp.out)) (x : T.IntQuad) :
    Jacobian.gal (finitePlace p hp.out) g (T.intEmbedding x) =
      T.intEmbedding (if (s.localBits (finitePlace p hp.out) g).2 then star x else x) := by
  change Jacobian.gal (finitePlace p hp.out) g (T.embedding (T.intToField x)) = _
  rw [T.embedding_action]
  cases (s.localBits (finitePlace p hp.out) g).2
  · rfl
  · apply congrArg T.embedding
    change star (T.intToField x) = T.intToField (star x)
    ext <;> rfl

end GoodQuadratic
end PairSeed

#print axioms PairSeed.outsideTwist_map
#print axioms PairSeed.outside_quadratic
#print axioms PairSeed.GoodQuadratic.residue_irreducible
#print axioms PairSeed.GoodQuadratic.left_star
#print axioms PairSeed.GoodQuadratic.embedding_left
#print axioms PairSeed.GoodQuadratic.embedding_action
#print axioms PairSeed.GoodQuadratic.intEmbedding_action
end
end Seven.Tower.Pairing
