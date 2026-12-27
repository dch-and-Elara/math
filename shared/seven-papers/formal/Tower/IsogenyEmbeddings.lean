import Tower.IsogenyNorm
import Tower.IsogenyModels
import Tower.AbsoluteTwist
import Mathlib.FieldTheory.KummerPolynomial

namespace Seven.Tower.Isogeny
open Seven.Descent Seven.Descent.Global Primes.Data Polynomial
noncomputable section

abbrev Emb (a : Side) := K a →ₐ[ℚ] L
abbrev PairIndex := Bool × Bool

def pairRoot : L := RationalSites.root 3

theorem pairRoot_sq : pairRoot ^ 2 = 3 := by
  simpa [pairRoot] using RationalSites.sq 3

theorem pairRoot_ne_neg : pairRoot ≠ -pairRoot := by
  intro h
  have h' : 2*pairRoot = 0 := by linear_combination h
  have hz := (mul_eq_zero.mp h').resolve_left (by norm_num)
  have hs := pairRoot_sq
  rw [hz,zero_pow (by decide)] at hs
  norm_num at hs

def base : S →ₐ[ℚ] L :=
  QuadraticAlgebra.lift ⟨pairRoot,by simpa [pow_two] using pairRoot_sq⟩

def baseAt (p : Bool) : S →ₐ[ℚ] L :=
  base.comp (conjugation p).toAlgHom

theorem base_root (p : Bool) :
    baseAt p (⟨0,1⟩ : S) = if p then -pairRoot else pairRoot := by
  cases p <;> simp [baseAt,base,conjugation,QuadraticAlgebra.lift] <;> rfl

def extension (a : Side) (p : Bool) : Emb a := by
  letI : Algebra S L := (baseAt p).toAlgebra
  letI : IsScalarTower ℚ S L := IsScalarTower.of_algebraMap_eq
    (fun x => ((baseAt p).commutes x).symm)
  exact (IsAlgClosed.lift : K a →ₐ[S] L).restrictScalars ℚ

theorem extension_base (a : Side) (p : Bool) (x : S) :
    extension a p (algebraMap S (K a) x) = baseAt p x := by
  letI : Algebra S L := (baseAt p).toAlgebra
  exact (IsAlgClosed.lift : K a →ₐ[S] L).commutes x

def conjugateRoot (a : Side) (q : Bool) : K a ≃ₐ[S] K a :=
  if q then QuadraticAlgebra.starAlgEquiv else AlgEquiv.refl

def embedding (a : Side) (i : PairIndex) : Emb a :=
  (extension a i.1).comp (((conjugateRoot a i.2).restrictScalars ℚ).toAlgHom)

theorem embedding_base (a : Side) (i : PairIndex) (x : S) :
    embedding a i (algebraMap S (K a) x) = baseAt i.1 x := by
  change extension a i.1 (conjugateRoot a i.2 (algebraMap S (K a) x)) = _
  rw [AlgEquiv.commutes,extension_base]

theorem embedding_rad (a : Side) (i : PairIndex) :
    embedding a i (rad a) = if i.1 then -pairRoot else pairRoot :=
  (embedding_base a i (⟨0,1⟩ : S)).trans (base_root i.1)

theorem embedding_injective (a : Side) : Function.Injective (embedding a) := by
  rintro ⟨p,q⟩ ⟨r,t⟩ h
  have hr := DFunLike.congr_fun h (rad a)
  rw [embedding_rad,embedding_rad] at hr
  have hp : p = r := by
    cases p <;> cases r <;> simp_all [pairRoot_ne_neg,Ne.symm pairRoot_ne_neg]
  subst r
  have he : conjugateRoot a q (root a) = conjugateRoot a t (root a) :=
    (extension a p).injective (DFunLike.congr_fun h (root a))
  have hn : root a ≠ star (root a) := by cases a <;> decide +kernel
  have hq : q = t := by
    cases q <;> cases t <;> simp_all [conjugateRoot,hn,Ne.symm hn]
  rw [hq]

def labels (a : Side) : PairIndex ≃ Emb a := by
  have h : Nat.card PairIndex = Nat.card (Emb a) := by
    classical
    rw [Nat.card_eq_fintype_card (α := Emb a),AlgHom.card,degree,
      Nat.card_eq_fintype_card (α := PairIndex)]
    decide
  exact Equiv.ofBijective (embedding a)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨embedding_injective a,h⟩)

theorem embedding_pair (a : Side) (p q : Bool) :
    pairQuadratic a (if p then -pairRoot else pairRoot) (embedding a (p,q) (theta a)) = 0 := by
  have h := congrArg (embedding a (p,q)) (pair_theta a)
  cases a <;> simpa only [pairQuadratic,map_add,map_sub,map_mul,map_pow,map_ofNat,
    map_zero,embedding_rad] using h

theorem exists_exchange : ∃ g : Absolute, g pairRoot = -pairRoot := by
  have hi : Irreducible (X^2-C (3:ℚ)) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two fun x h =>
      (show ¬IsSquare (3:ℚ) by decide +kernel) ⟨x,h.symm.trans (sq x)⟩
  have hm : minpoly ℚ pairRoot = X^2-C (3:ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hi (by simp [pairRoot_sq])
      (monic_X_pow_sub_C _ (by decide))).symm
  apply minpoly.exists_algEquiv_of_root' (Algebra.IsIntegral.isIntegral pairRoot).isAlgebraic
  rw [hm]
  simp [pairRoot_sq]

theorem embedding_norm (a : Side) (p : Bool) (x : K a) :
    baseAt p (relativeNorm a x) = embedding a (p,false) x * embedding a (p,true) x := by
  rw [← extension_base a p, norm_product,map_mul]
  rfl

theorem base_conjugation (p c : Bool) (x : S) :
    baseAt p (conjugation c x) = baseAt (p ^^ c) x := by
  cases p <;> cases c <;> simp [baseAt,conjugation]

theorem embedding_transfer (a b : Side) (c p q : Bool) (x : K a) :
    embedding b (p,q) (normInto a b c x) =
      embedding a (p ^^ c,false) x * embedding a (p ^^ c,true) x := by
  change embedding b (p,q) (algebraMap S (K b) (conjugation c (relativeNorm a x))) = _
  rw [embedding_base,base_conjugation,embedding_norm]

end
end Seven.Tower.Isogeny
