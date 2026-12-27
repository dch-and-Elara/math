import Tower.SignedHalfChart
import Tower.SignedComparison

namespace Seven.Tower.Pairing
open Polynomial RationalSites Primes.Data Seven.Mumford NeighborPicard
noncomputable section
namespace PairSeed

/-- The two different principal functions in the differential have the
same value after the base point corrections at infinity and zero. -/
theorem reciprocal (s : PairSeed) :
    crossEval s.left s.right ≠ 0 ∧
    crossEval s.right s.left * s.right.U[0]!^2 =
      crossEval s.left s.right * s.left.U[0]!^2 := by
  cases s <;> decide +kernel

theorem cups_boundary (s : PairSeed) (g h k : Absolute) :
    g (s.globalCorrection h k) / s.globalCorrection (g*h) k *
      s.globalCorrection g (h*k) / s.globalCorrection g h =
    (algebraMap ℚ L (crossEval s.left s.right)) ^
      (bit (s.bits g).1 * bit (s.bits h).1 * bit (s.bits k).2) /
    (algebraMap ℚ L (crossEval s.left s.right)) ^
      (bit (s.bits g).1 * bit (s.bits h).2 * bit (s.bits k).2) := by
  have hn := (_root_.map_ne_zero (algebraMap ℚ L)).mpr s.reciprocal.1
  rw [s.globalCorrection_boundary,← zpow_sub₀ hn]
  congr 1
  unfold exp
  ring

structure GlobalUse (s : PairSeed) : Prop where
  smooth : s.twist ≠ 0
  supported : ∀ r, Signed.Graph (s.source r) (s.sourceScale r) (Signed.eigen s r)
  disjoint : ∀ x : L, QPoly.eval x s.left.U = 0 → QPoly.eval x s.right.U ≠ 0
  moveBase : let d := algebraMap ℚ L s.twist
             let I := curveGraph d X 0
             ∃ hI : IsUnit (I : FracIdeal (Coordinate s.twist L)), (2:ℕ) • idealClass I hI = 0
  first : ∀ e : L, e^2 = algebraMap ℚ L s.a →
    s.sourceIdeal false e * s.sourceIdeal false (-e) =
      Ideal.span {coordC (algebraMap ℚ L s.twist) (qpol s.left.U)}
  second : ∀ e : L, e^2 = algebraMap ℚ L s.b →
    let d := algebraMap ℚ L s.twist
    s.sourceIdeal true e * s.sourceIdeal true (-e) * Ideal.span {coordC d (X^2)} =
      Ideal.span {coordC d (qpol s.right.U)} * curveGraph d X 0 ^ 4
  reciprocity : crossEval s.left s.right ≠ 0 ∧
    crossEval s.right s.left * s.right.U[0]!^2 =
      crossEval s.left s.right * s.left.U[0]!^2
  continuous : IsLocallyConstant (Function.uncurry s.globalCorrection)
  nonzero : ∀ g h, s.globalCorrection g h ≠ 0
  boundary : ∀ g h k : Absolute,
    g (s.globalCorrection h k) / s.globalCorrection (g*h) k *
      s.globalCorrection g (h*k) / s.globalCorrection g h =
    (algebraMap ℚ L (crossEval s.left s.right)) ^
      (bit (s.bits g).1 * bit (s.bits h).1 * bit (s.bits k).2) /
    (algebraMap ℚ L (crossEval s.left s.right)) ^
      (bit (s.bits g).1 * bit (s.bits h).2 * bit (s.bits k).2)

theorem global_use (s : PairSeed) : s.GlobalUse where
  smooth := s.twist_ne
  supported := Signed.graph s
  disjoint := s.source_disjoint
  moveBase := s.twice_zero_branch
  first := s.source_graph_opposite false
  second := s.right_principal_quotient
  reciprocity := s.reciprocal
  continuous := s.globalCorrection_lc
  nonzero _ _ := mul_ne_zero (zpow_ne_zero _ s.correction_nonzero.1)
    (zpow_ne_zero _ s.correction_nonzero.2)
  boundary := s.cups_boundary

end PairSeed
end
#print axioms PairSeed.global_use
end Seven.Tower.Pairing
