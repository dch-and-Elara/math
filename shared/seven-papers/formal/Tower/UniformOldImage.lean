import Tower.UniformOldScalar
import Tower.UniformTransport

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField Seven.Tower.Primes
noncomputable section

abbrev SquarePlace := {p : ℕ // p ∈ squarePairPlaces}

instance squarePlace_fact (p : SquarePlace) : Fact p.val.Prime := by
  refine ⟨?_⟩
  rcases p with ⟨p,hp⟩
  change p.Prime
  simp only [squarePairPlaces,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-! The geometric input is the closed-point evaluation description,
with the monic change of variables and the degree of the point.
We derive the equalities of the images at all square-twist places. -/
structure OldEvaluation (a : Side) where
  realPoints : Type
  real : ClosedPointEvaluation ℝ (Fibre a 0) realPoints
  finitePoints : SquarePlace → Type
  finite : ∀ l : SquarePlace, ClosedPointEvaluation ℚ_[l.val] (Fibre a l.val) (finitePoints l)
  image : ℤ → (l : ℕ) → Subgroup (Fibre a l)
  real_value : ∀ d, d ≠ 0 → image d 0 = real.kummer (d:ℝ)
  finite_value : ∀ (p : SquarePlace) (d : ℤ), d ≠ 0 → image d p.val = (finite p).kummer (d:ℚ_[p.val])

namespace OldEvaluation
variable {a : Side} (E : OldEvaluation a)

lemma rescale {d : ℤ} (nd : d ≠ 0) {m : ℕ} (nm : m ≠ 0)
    (R : IsSquare (m:ℝ)) (P : ∀ p : SquarePlace, IsSquare (m:ℚ_[p.val])) :
    ∀ l, l = 0 ∨ l ∈ squarePairPlaces → E.image (d*m) l = E.image d l := by
  have hdm : d*(m:ℤ) ≠ 0 := mul_ne_zero nd (Int.natCast_ne_zero.mpr nm)
  intro l hl
  rcases hl with rfl|hl
  · rw [E.real_value _ hdm,E.real_value _ nd,Int.cast_mul,Int.cast_natCast]
    obtain ⟨x,hx⟩ := R
    have nonzero : x ≠ 0 := by
      intro h
      exact (Nat.cast_ne_zero.mpr nm : (m:ℝ) ≠ 0) (by rw [hx,h,zero_mul])
    exact E.real.kummer_rescale (Int.cast_ne_zero.mpr nd) nonzero
      (congrArg (fun y : ℝ => (d:ℝ)*y) (hx.trans (sq x).symm))
  · let p : SquarePlace := ⟨l,hl⟩
    let _ : Fact l.Prime := squarePlace_fact p
    change E.image (d*m) p.val = E.image d p.val
    rw [E.finite_value p _ hdm,E.finite_value p _ nd,Int.cast_mul,Int.cast_natCast]
    obtain ⟨x,hx⟩ := P p
    have nonzero : x ≠ 0 := by
      intro h
      exact (Nat.cast_ne_zero.mpr nm : (m:ℚ_[p.val]) ≠ 0) (by rw [hx,h,zero_mul])
    exact (E.finite p).kummer_rescale (Int.cast_ne_zero.mpr nd) nonzero
      (congrArg (fun y : ℚ_[p.val] => (d:ℚ_[p.val])*y) (hx.trans (sq x).symm))

theorem two_new {B : Built} (F : FullPrimeFamily B) {p q : ℕ}
    (hp : F.family.D.good p) (hq : F.family.D.good q)
    (d : ℤ) (nd : d ≠ 0) :
    ∀ l, l = 0 ∨ l ∈ squarePairPlaces → E.image (d*↑(p*q)) l = E.image d l := by
  have nz : p*q ≠ 0 := mul_ne_zero (F.family.D.prime p hp).ne_zero (F.family.D.prime q hq).ne_zero
  exact E.rescale nd nz (Real.isSquare_iff.mpr (by positivity)) (fun l => by
    rw [Nat.cast_mul]
    exact F.pair_square hp hq l.property)

theorem complete_pairs {B : Built} (F : FullPrimeFamily B) (S : Finset ℕ)
    (d : ℤ) (nd : d ≠ 0) :
    ∀ l, l = 0 ∨ l ∈ squarePairPlaces →
      E.image (d*↑(∏ i ∈ S, F.family.D.P i * F.family.D.Q i)) l = E.image d l := by
  have nz : (∏ i ∈ S, F.family.D.P i * F.family.D.Q i) ≠ 0 := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S h ih =>
      rw [Finset.prod_insert h]
      exact mul_ne_zero (mul_ne_zero (F.family.D.prime _ (F.family.D.ok (2*i)).1).ne_zero
        (F.family.D.prime _ (F.family.D.ok (2*i+1)).1).ne_zero) ih
  exact E.rescale nd nz (Real.isSquare_iff.mpr (by positivity))
    (fun p => F.paired_square S p.property)

theorem archived_pair (d : ℤ) (nd : d ≠ 0) :
    ∀ l, l = 0 ∨ l ∈ squarePairPlaces → E.image (d*941257) l = E.image d l := by
  exact E.rescale nd (m := 941257) (by decide) (Real.isSquare_iff.mpr (by positivity))
    (fun l => seed_pair_square l.property)

end OldEvaluation

#print axioms OldEvaluation.complete_pairs
#print axioms OldEvaluation.two_new
#print axioms OldEvaluation.archived_pair
end
end Seven.Tower.Uniform
