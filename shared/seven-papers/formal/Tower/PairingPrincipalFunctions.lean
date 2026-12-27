import Tower.PairingHalfLocal

namespace Seven.Tower.Pairing
open Polynomial NeighborPicard Seven.Mumford
noncomputable section

variable {K : Type} [Field K] [Algebra ℚ K]

namespace PairSeed

/-- The principal function for the differential of the right divisor is
`U_Q(X)/X²`. This is the affine Cartier equation after clearing its
denominator. The product with the opposite ordinate uses the same
zero-branch base point twice, so the branch ideal occurs to power four. -/
theorem right_principal_quotient (s : PairSeed) (e : K) (he : e^2 = algebraMap ℚ K s.b) :
    let d := algebraMap ℚ K s.twist
    s.sourceIdeal true e * s.sourceIdeal true (-e) * Ideal.span {coordC d (X^2)} =
      Ideal.span {coordC d (qpol s.right.U)} * curveGraph d X 0 ^ 4 := by
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  let d := algebraMap ℚ K s.twist
  have hd : d ≠ 0 := (_root_.map_ne_zero (algebraMap ℚ K)).mpr s.twist_ne
  have hX : Ideal.span {coordC d (X^2)} = (Ideal.span {coordC d X})^2 := by
    rw [map_pow,pow_two (coordC d X),pow_two (Ideal.span {coordC d X}),
      Ideal.span_singleton_mul_span_singleton]
  change s.sourceIdeal true e * s.sourceIdeal true (-e) * Ideal.span {coordC d (X^2)} = _
  rw [s.source_graph_opposite true e he,show (4:ℕ) = 2*2 by decide,pow_mul,branch_at_zero hd]
  exact congrArg (fun I => Ideal.span {coordC d (qpol s.right.U)}*I) hX

/-- At the bit 1 of the left character the first argument in the
Albanese–Picard cup is principal with function `(Y-H)/W`.
`half_graph` supplies the tangency multiplicity two and the opposite
graph identity supplies the denominator. -/
theorem half_principal_quotient (s : PairSeed) (m e : K)
    (hm : QPoly.eval m s.halfInput.D = 0) (he : e^2 = algebraMap ℚ K s.a) :
    let d := algebraMap ℚ K s.twist
    let W := halfAbscissa s.halfInput m
    let H := halfOrdinate s.halfInput m e
    s.sourceIdeal false e * s.halfIdeal m e * Ideal.span {coordC d W} =
      Ideal.span {coordY d-coordC d H} * s.halfIdeal m (-e) := by
  let d := algebraMap ℚ K s.twist
  let W := halfAbscissa s.halfInput m
  let H := halfOrdinate s.halfInput m e
  have h₁ : s.sourceIdeal false e * s.halfIdeal m e ^ 2 = Ideal.span {coordY d-coordC d H} := by
    simpa [sourceIdeal,source,ordinate,sourceScale,halfIdeal,d,W,H] using (s.half_graph m e hm he).1
  have hH : halfOrdinate s.halfInput m (-e) = -H := by
    simp [H,halfOrdinate,map_neg,neg_mul]
  have h₂ : s.halfIdeal m e * s.halfIdeal m (-e) = Ideal.span {coordC d W} := by
    unfold halfIdeal
    rw [hH]
    exact (s.half_graph m e hm he).2
  change _ * Ideal.span {coordC d W} = _
  rw [← h₂,← mul_assoc,mul_assoc (s.sourceIdeal false e),← pow_two,h₁]

end PairSeed

#print axioms PairSeed.right_principal_quotient
#print axioms PairSeed.half_principal_quotient
end
end Seven.Tower.Pairing
