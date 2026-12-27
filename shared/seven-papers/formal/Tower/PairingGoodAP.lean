import Tower.PairingLocalComparison
import Tower.PairingMoving

namespace Seven.Tower.Pairing
open scoped BigOperators
noncomputable section

namespace PairSeed

/-- Away from the listed support the affine equation has nonsingular
special fibre and the two finite graph supports are disjoint. The
specialization of the twisting scalar is the residue of its unit. -/
theorem good_affine_conditions (s : PairSeed) {p : ℕ} [hp : Fact p.Prime]
    (ho : ¬ p ∣ s.supportProduct) {k : Type*} [Field k] [Algebra (ZMod p) k] (x : k)
    (D : ℤ_[p]ˣ) (y : k)
    (hy : y^2 = algebraMap (ZMod p) k (PadicInt.toZMod (D : ℤ_[p])) * curveF x) :
    (2*y ≠ 0 ∨ algebraMap (ZMod p) k (PadicInt.toZMod (D : ℤ_[p])) * curveDeriv x ≠ 0) ∧
    (s.reducedLeft x ≠ 0 ∨ s.reducedRight x ≠ 0) ∧
    s.reducedLeft (0:k) ≠ 0 ∧ s.reducedRight (0:k) ≠ 0 := by
  obtain ⟨h,disjoint,hleft,hright⟩ := s.outside_geometry ho x
  have hD : algebraMap (ZMod p) k (PadicInt.toZMod (D : ℤ_[p])) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((D.isUnit.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).ne_zero)
  have h₂' : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun hh => s.outside_odd ho ((Nat.dvd_prime_two_le Nat.prime_two hp.out.two_le).1 hh)
  have h₂ : (2 : k) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap (ZMod p) k)).mpr h₂'
  refine ⟨?_,disjoint,hleft,hright⟩
  by_cases hy0 : y = 0
  · rw [hy0,zero_pow (by decide : 2 ≠ 0)] at hy
    have hf := (mul_eq_zero.mp hy.symm).resolve_left hD
    exact Or.inr (mul_ne_zero hD (h.resolve_left (fun hn => hn hf)))
  · exact Or.inl (mul_ne_zero h₂ hy0)

end PairSeed

section Horizontal
variable {Pts U G : Type*} [CommGroup U] [CommGroup G]

/-- Once the moving section avoids the forbidden points on the special
fibre, a principal function has one vertical factor on the component.
This structure records the pointwise evaluations before cancelling it.
Weights are degrees with multiplicity and may include negative terms. -/
structure HorizontalEvaluation (j : U →* G) where
  points : Finset Pts
  weight : Pts → ℤ
  degree_zero : ∑ i ∈ points, weight i = 0
  pointValue : Pts → G
  vertical : G
  regularUnit : ∀ i ∈ points, ∃ u : U, pointValue i = vertical * j u

def HorizontalEvaluation.value {j : U →* G} (P : HorizontalEvaluation (Pts:=Pts) j) : G :=
  ∏ i ∈ P.points, P.pointValue i ^ P.weight i

theorem HorizontalEvaluation.in_units {j : U →* G} (P : HorizontalEvaluation (Pts:=Pts) j) :
    P.value ∈ j.range :=
  evaluation_integral_after_cancellation P.points P.weight j P.pointValue P.vertical
    P.regularUnit P.degree_zero

end Horizontal

namespace LocalBrauerComparison

def commonQuadraticCochain (v : RationalSites.Place) (e c : LocalClosure v) :
    LocalTwoCochain v :=
  fun g h => if localBit v e g && localBit v e h then c else 1

theorem commonQuadraticCochain_cyclic (v : RationalSites.Place) (e : LocalClosure v)
    (c : RationalSites.completion v) :
    commonQuadraticCochain v e (algebraMap (RationalSites.completion v) (LocalClosure v) c) =
      cyclicCochain v e c := by
  funext g h
  unfold commonQuadraticCochain cyclicCochain
  cases localBit v e g <;> cases localBit v e h <;> simp [bit]

def IsMultiplicativeCocycle (v : RationalSites.Place) (γ : LocalTwoCochain v) : Prop :=
  ∀ g h k, Jacobian.gal v g (γ h k) * γ g (h*k) = γ (g*h) k * γ g h

/-- At a good odd place with common nonsplit character, the only possibly
nontrivial value of the quadratic AP representative is at the two
nonidentity arguments. The two cup evaluations are taken on moved
degree-zero divisors. This theorem cancels their vertical factors,
forms the quotient in the ring of integers, and applies the unit norm
argument. Its cocycle condition is the single `(τ,τ,τ)` identity. -/
theorem from_moved_evaluations {B : RelativeBrauer} (F : LocalBrauerComparison B)
    {p : ℕ} [hp : Fact p.Prime] (h₂ : p ≠ 2) (d : ℤ_[p]) (hd : IsUnit d)
    (e : LocalClosure (finitePlace p hp.out))
    (he : e^2 = algebraMap (RationalSites.completion (finitePlace p hp.out)) _ (d : ℚ_[p]))
    (j : QuadraticAlgebra ℤ_[p] d 0 →+* LocalClosure (finitePlace p hp.out))
    (hj : ∀ a : ℤ_[p], j (algebraMap ℤ_[p] _ a) =
      algebraMap (RationalSites.completion (finitePlace p hp.out)) _ (a : ℚ_[p]))
    (hj' : Function.Injective j)
    (τ : LocalGalois (finitePlace p hp.out)) (hτ : localBit _ e τ = true)
    (hτ₂ : localBit _ e (τ*τ) = false)
    (starAction : ∀ x, Jacobian.gal (finitePlace p hp.out) τ (j x) = j (star x))
    {Pts₁ Pts₂ : Type*}
    (uMap : (QuadraticAlgebra ℤ_[p] d 0)ˣ →*
      (LocalClosure (finitePlace p hp.out))ˣ)
    (uMap_eq : ∀ x, (uMap x : LocalClosure (finitePlace p hp.out)) = j x)
    (first : HorizontalEvaluation (Pts:=Pts₁) uMap)
    (second : HorizontalEvaluation (Pts:=Pts₂) uMap)
    (ε : (QuadraticAlgebra ℤ_[p] d 0)ˣ)
    (hcocycle : IsMultiplicativeCocycle (finitePlace p hp.out) (commonQuadraticCochain (finitePlace p hp.out) e
      ((first.value / (second.value * uMap ε) : (LocalClosure (finitePlace p hp.out))ˣ) :
        LocalClosure (finitePlace p hp.out))))
    (u : B.Br (finitePlace p hp.out))
    (raw : F.represents (finitePlace p hp.out) (fun g h =>
      if localBit _ e g && localBit _ e h then
        ((first.value / (second.value * uMap ε) : (LocalClosure (finitePlace p hp.out))ˣ) :
          LocalClosure (finitePlace p hp.out))
      else 1) u) :
    u = 0 := by
  have hττ := hcocycle τ τ τ
  simp only [commonQuadraticCochain,hτ,hτ₂,Bool.and_false,Bool.false_and,
    Bool.and_self,ite_true,Bool.false_eq_true,ite_false,one_mul,mul_one] at hττ
  obtain ⟨x,hx⟩ := first.in_units
  obtain ⟨y,hy⟩ := second.in_units
  let t := x/(y*ε)
  have het : ((first.value / (second.value * uMap ε) :
      (LocalClosure (finitePlace p hp.out))ˣ) : LocalClosure (finitePlace p hp.out)) = j t := by
    rw [← hx,← hy,← map_mul,← map_div,uMap_eq]
  have ht : star (t : QuadraticAlgebra ℤ_[p] d 0) = t := by
    apply hj'
    rw [← starAction,← het,hττ]
  obtain ⟨a,ha⟩ := fixed_integral_unit d t ht
  let L : LocalSymbol := ⟨finitePlace p hp.out, (d : ℚ_[p]), ((a : ℤ_[p]) : ℚ_[p])⟩
  have h₁ : L.radicand ≠ 0 := PadicInt.coe_ne_zero.mpr hd.ne_zero
  have h₂' : L.parameter ≠ 0 := PadicInt.coe_ne_zero.mpr a.ne_zero
  have eq : (fun g h =>
      if localBit _ e g && localBit _ e h then
        ((first.value / (second.value * uMap ε) : (LocalClosure (finitePlace p hp.out))ˣ) :
          LocalClosure (finitePlace p hp.out))
      else 1) = cyclicCochain L.place e L.parameter := by
    funext g h
    have hx := het.trans (congrArg j ha)
    rw [hj] at hx
    unfold cyclicCochain
    change (if localBit (finitePlace p hp.out) e g && localBit (finitePlace p hp.out) e h
      then _ else 1) =
        (algebraMap (RationalSites.completion (finitePlace p hp.out)) _ ((a : ℤ_[p]) : ℚ_[p])) ^
          (bit (localBit (finitePlace p hp.out) e g) * bit (localBit (finitePlace p hp.out) e h))
    cases localBit (finitePlace p hp.out) e g <;> cases localBit (finitePlace p hp.out) e h <;>
      simp [bit,hx] <;> rfl
  rw [eq] at raw
  exact (F.unique _ _ _ _ raw (F.cyclic L h₁ h₂' e he)).trans
    (B.unit_class_zero h₂ d hd a h₁)

end LocalBrauerComparison

#print axioms HorizontalEvaluation.in_units
#print axioms LocalBrauerComparison.from_moved_evaluations
end
end Seven.Tower.Pairing
