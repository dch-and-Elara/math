import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Eval.Coeff

namespace Width.OddCycle

open Polynomial

def halfTrace {K : Type*} [Field K] (w : K) : K :=
  (w + w⁻¹) / 2

def rootValue {K : Type*} [Field K] (m : ℕ) (w : K) : K :=
  (m : K) * halfTrace w / (1 + halfTrace w)

theorem map_eval_int {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (p : ℤ[X]) (x : K) :
    f (p.eval₂ (Int.castRingHom K) x) = p.eval₂ (Int.castRingHom L) (f x) := by
  rw [Polynomial.hom_eval₂]
  have hc : f.comp (Int.castRingHom K) = Int.castRingHom L := by
    apply RingHom.ext
    intro a
    simp
  rw [hc]

private theorem map_rootValue {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (m : ℕ) (w : K) :
    f (rootValue m w) = rootValue m (f w) := by
  simp [rootValue, halfTrace, map_ofNat]

/-- Two primitive roots of the same order induce embeddings of the same
cyclotomic field. Integer polynomial identities in their transformed values
transport along the two embeddings. -/
theorem transport_rootValue {n : ℕ} (hn : 0 < n) {u v : ℂ}
    (hu : IsPrimitiveRoot u n) (hv : IsPrimitiveRoot v n) (m : ℕ)
    (p : ℤ[X]) (hp : p.eval₂ (Int.castRingHom ℂ) (rootValue m u) = 0) :
    p.eval₂ (Int.castRingHom ℂ) (rootValue m v) = 0 := by
  let P := cyclotomic n ℚ
  let : Fact (Irreducible P) := ⟨cyclotomic.irreducible_rat hn⟩
  have hroot (x : ℂ) (hx : IsPrimitiveRoot x n) :
      P.eval₂ (algebraMap ℚ ℂ) x = 0 := by
    rw [eval₂_eq_eval_map, show P.map (algebraMap ℚ ℂ) = cyclotomic n ℂ from map_cyclotomic _ _]
    exact hx.isRoot_cyclotomic hn
  let f (x : ℂ) (hx : IsPrimitiveRoot x n) : AdjoinRoot P →+* ℂ :=
    AdjoinRoot.lift (algebraMap ℚ ℂ) x (hroot x hx)
  let w := rootValue m (AdjoinRoot.root P)
  have hvalue (x : ℂ) (hx : IsPrimitiveRoot x n) : f x hx w = rootValue m x := by
    rw [show w = rootValue m (AdjoinRoot.root P) from rfl, map_rootValue]
    congr 1
    exact AdjoinRoot.lift_root (hroot x hx)
  have hz : p.eval₂ (Int.castRingHom (AdjoinRoot P)) w = 0 := by
    apply (f u hu).injective
    rw [map_eval_int, hvalue u hu, map_zero]
    exact hp
  have h := congrArg (f v hv) hz
  rwa [map_eval_int, hvalue v hv, map_zero] at h

#print axioms transport_rootValue

end Width.OddCycle
