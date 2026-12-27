import Tower.PairingGraphs
import Tower.PairingClasses
import Tower.PairingTotals

namespace Seven.Tower.Pairing
open Seven.Mumford Polynomial
noncomputable section

inductive PairSeed
  | minus79 | common85121 | positive85121 | positive3617
  deriving DecidableEq

namespace PairSeed

def twist : PairSeed → ℚ
  | .minus79 => -79
  | .common85121 => -19*85121
  | .positive85121 => 1501*85121
  | .positive3617 => 1501*3617

def left : PairSeed → MumfordPair
  | .minus79 => P2
  | _ => P1

def right : PairSeed → MumfordPair
  | .minus79 => P4
  | .common85121 => P3
  | _ => P2

def a : PairSeed → ℚ
  | .minus79 => 1/13
  | .common85121 => 85121
  | .positive85121 => -79*85121
  | .positive3617 => -79*3617

def b : PairSeed → ℚ
  | .minus79 => 79/19
  | .common85121 => 85121
  | .positive85121 => -247*85121
  | .positive3617 => -247*3617

def scale : PairSeed → ℚ
  | .minus79 | .common85121 => 1
  | _ => 1/13

theorem transport (s : PairSeed) :
    -s.left.A * s.a = s.twist ∧ -s.right.A * s.b * s.scale^2 = s.twist := by
  cases s <;> norm_num [left,right,a,b,scale,twist,P1,P2,P3,P4]

theorem reciprocity_value (s : PairSeed) : crossEval s.left s.right =
    match s with
    | .minus79 => 1024/9
    | .common85121 => 713728/81
    | _ => -108 := by
  cases s
  · exact cross_evaluations.2.2.1
  · exact cross_evaluations.2.1
  · exact cross_evaluations.1
  · exact cross_evaluations.1

def leftK : PairSeed → QPoly
  | .minus79 => K2
  | _ => K1

def rightK : PairSeed → QPoly
  | .minus79 => K4
  | .common85121 => K3
  | _ => K2

theorem leftIdentity (s : PairSeed) : CurveIdentity s.left s.leftK := by
  cases s
  · exact mumford2_identity
  · exact mumford1_identity
  · exact mumford1_identity
  · exact mumford1_identity

theorem rightIdentity (s : PairSeed) : CurveIdentity s.right s.rightK := by
  cases s
  · exact mumford4_identity
  · exact mumford3_identity
  · exact mumford2_identity
  · exact mumford2_identity

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The monic quintic used to apply odd-model two-descent. The same
change scales each quadratic abscissa evaluation by d². -/
theorem monic_change (d x y u v : K) (hy : y^2 = d*curveF x) :
    (d^2*y)^2 = (d*x)*((d*x)^4-60*d*(d*x)^3+798*d^2*(d*x)^2-
      3852*d^3*(d*x)+297*d^4) ∧
    (d*x)^2+(d*u)*(d*x)+d^2*v = d^2*(x^2+u*x+v) := by
  constructor
  · rw [mul_pow,hy]
    unfold curveF
    ring
  · ring

theorem points (s : PairSeed) (e w x : K)
    (he : e^2 = algebraMap ℚ K s.a) (hw : w^2 = algebraMap ℚ K s.b) :
    (QPoly.eval x s.left.U = 0 → curvePoint s.twist x (e * QPoly.eval x s.left.V)) ∧
    (QPoly.eval x s.right.U = 0 →
      curvePoint s.twist x ((w * algebraMap ℚ K s.scale) * QPoly.eval x s.right.V)) := by
  obtain ⟨h₁,h₂⟩ := s.transport
  refine ⟨transported_point s.leftIdentity ?_,transported_point s.rightIdentity ?_⟩
  · rw [he,← map_neg,← map_mul,h₁]
  · rw [mul_pow,hw,← map_pow,← map_neg,← mul_assoc,← map_mul,← map_mul,h₂]

def halfInput : PairSeed → ScalarInput
  | .minus79 => input1027
  | _ => input19

/-- This joins each concrete transported input to its half chart, using
the same polynomial and slope as in the local invariant calculations. -/
theorem half_graph (s : PairSeed) (m e : K)
    (hm : QPoly.eval m s.halfInput.D = 0) (he : e^2 = algebraMap ℚ K s.a) :
    let d := algebraMap ℚ K s.twist
    let H := halfOrdinate s.halfInput m e
    let W := halfAbscissa s.halfInput m
    curveGraph d (qpol s.left.U) (C e * qpol s.left.V) * curveGraph d W H ^ 2 =
        Ideal.span {coordY d - coordC d H} ∧
    curveGraph d W H * curveGraph d W (-H) = Ideal.span {coordC d W} := by
  dsimp only
  have htw : s.twist ≠ 0 := by cases s <;> norm_num [twist]
  have hd : algebraMap ℚ K s.twist ≠ 0 := fun e => htw ((algebraMap ℚ K).injective
    (e.trans (map_zero _).symm))
  have ht : algebraMap ℚ K s.twist = -(algebraMap ℚ K s.left.A)*e^2 := by
    rw [he,← map_neg,← map_mul,s.transport.1]
  cases s with
  | minus79 =>
    have h := graph1027 _ e m hd (by simpa only [left,P2,map_ofNat] using ht) hm
    change curveGraph _ (qpol input1027.P.U) (halfOrdinate input1027 m e) * _ = _ ∧ _ at h
    rw [half_source_graph] at h
    exact h
  | common85121 | positive85121 | positive3617 =>
    have h := graph19 _ e m hd (by simpa only [left,P1,map_ofNat] using ht) hm
    change curveGraph _ (qpol input19.P.U) (halfOrdinate input19 m e) * _ = _ ∧ _ at h
    rw [half_source_graph] at h
    exact h

/-- A local slope in the completion is kept fixed under passage to an
extension containing the ordinate's quadratic multiplier. -/
theorem half_graph_over_extension (s : PairSeed) {E : Type*} [Field E] [Algebra ℚ E]
    (i : K →ₐ[ℚ] E) (m : K) (e : E)
    (hm : QPoly.eval m s.halfInput.D = 0) (he : e^2 = algebraMap ℚ E s.a) :
    let d := algebraMap ℚ E s.twist
    let H := halfOrdinate s.halfInput (i m) e
    let W := halfAbscissa s.halfInput (i m)
    curveGraph d (qpol s.left.U) (C e * qpol s.left.V) * curveGraph d W H ^ 2 =
        Ideal.span {coordY d - coordC d H} ∧
    curveGraph d W H * curveGraph d W (-H) = Ideal.span {coordC d W} := by
  have hmap (f : QPoly) : i (QPoly.eval m f) = QPoly.eval (i m) f := by
    induction f with
    | nil => simp
    | cons a f ih => simp only [QPoly.eval,map_add,map_mul,AlgHom.commutes,ih]
  apply half_graph s (i m) e _ he
  rw [← hmap,hm,map_zero]

def splitPrimes : PairSeed → List ℕ
  | .minus79 => [3,5,11,17,41,71,79]
  | .common85121 => [2,5,11,13,17,19,41,79]
  | _ => [2,3,5,11,13,17,19,41,71]

def computedPrimes : PairSeed → List ℕ
  | .minus79 => [2,13,19]
  | .common85121 => [3,71,85121]
  | .positive85121 => [79,85121]
  | .positive3617 => [79,3617]

def supportProduct : PairSeed → ℕ
  | .minus79 => 2*3*5*11*13*17*19*41*71*79
  | .common85121 | .positive85121 => 2*3*5*11*13*17*19*41*71*79*85121
  | .positive3617 => 2*3*5*11*13*17*19*41*71*79*3617

theorem support_partition (s : PairSeed) :
    s.splitPrimes.prod * s.computedPrimes.prod = s.supportProduct := by cases s <;> decide

theorem outside_reduction_support (s : PairSeed) {p : ℕ} (hp : ¬p ∣ s.supportProduct) :
    ¬p ∣ 2*3*5*11*17*41*71 := by
  have h : 2*3*5*11*17*41*71 ∣ s.supportProduct := by cases s <;> decide
  exact fun e => hp (e.trans h)

private theorem prime_dvd_list {p : ℕ} (hp : p.Prime) {l : List ℕ} (hl : ∀ q ∈ l, q.Prime) :
    p ∣ l.prod ↔ p ∈ l := by
  induction l with
  | nil => simp [hp.not_dvd_one]
  | cons q l ih =>
    rw [List.prod_cons,hp.dvd_mul,Nat.dvd_prime (hl q (by simp)),or_iff_right hp.ne_one,
      ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)),List.mem_cons]

/-- The finite charts and the split places exhaust the primes at which
the branch discriminant, coefficients, character radicands or resultants
can require separate treatment. -/
theorem prime_cases (s : PairSeed) {p : ℕ} (hp : p.Prime) :
    p ∈ s.splitPrimes ∨ p ∈ s.computedPrimes ∨ ¬p ∣ s.supportProduct := by
  have hs : ∀ q ∈ s.splitPrimes, Nat.Prime q := by
    cases s <;> simp [splitPrimes] <;> norm_num
  have hc : ∀ q ∈ s.computedPrimes, Nat.Prime q := by
    have ha := Seed.seed85121.1
    have hb := Seed.seed3617.1
    cases s <;> simp [computedPrimes] <;> norm_num <;> aesop
  by_cases h : p ∣ s.supportProduct
  · rw [← s.support_partition,hp.dvd_mul,prime_dvd_list hp hs,prime_dvd_list hp hc] at h
    exact h.imp_right Or.inl
  · exact Or.inr (Or.inr h)

theorem split_at (s : PairSeed) {p : ℕ} [Fact p.Prime] (h : p ∈ s.splitPrimes) :
    IsSquare (algebraMap ℚ ℚ_[p] s.a) ∨ IsSquare (algebraMap ℚ ℚ_[p] s.b) := by
  cases s with
  | minus79 =>
    rcases minus_split h with h | h
    · obtain ⟨r,hr⟩ := h
      refine Or.inl ⟨r/13,?_⟩
      simp only [a,map_div₀,map_one,map_ofNat]
      rw [← sq,div_pow,sq,← hr]
      norm_num
    · obtain ⟨r,hr⟩ := h
      refine Or.inr ⟨r/19,?_⟩
      simp only [b,map_div₀,map_ofNat]
      rw [← sq,div_pow,sq,← hr]
      norm_num
  | common85121 => exact Or.inl (by simpa only [a,map_ofNat] using common_split h)
  | positive85121 =>
    simpa only [a,b,map_mul,map_neg,map_ofNat,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
      using positive_split85121 h
  | positive3617 =>
    simpa only [a,b,map_mul,map_neg,map_ofNat,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
      using positive_split3617 h

#print axioms points
#print axioms half_graph
#print axioms half_graph_over_extension
#print axioms prime_cases
#print axioms split_at
end PairSeed
end
end Seven.Tower.Pairing
