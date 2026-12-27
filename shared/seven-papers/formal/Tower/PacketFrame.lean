import Tower.UniformTraceModel
import Tower.PacketBatch
import Tower.PairingLocal

namespace Seven.Tower.Curves
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.Uniform
open Seven.Tower.Ambient Seven.Tower.RationalSites Seven.Tower.FixedField
open Seven.Tower.Uniform.OddCoordinates
noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- One common unramified quadratic chart at p, independent of the twist. -/
structure Frame (p : ℕ) [Fact p.Prime] where
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [localRing : IsLocalRing R]
  I : Ideal R
  [maximal : I.IsMaximal]
  [henselian : HenselianRing R I]
  T : TraceFrame I
  uniformizer : T.π = p
  inc : ℤ_[p] →+* R
  res : ZMod p →+* R ⧸ I
  residueDegree : Nat.card (R ⧸ I) = p^2
  compat : (Ideal.Quotient.mk I).comp inc = res.comp PadicInt.toZMod
  simple : residueUnit I (T.marked*(T.marked-T.σ T.marked)*
    (otherQuad T.σ T.other).eval T.marked)
  other : residueUnit I T.other

attribute [instance] Frame.ring Frame.dom Frame.localRing Frame.maximal Frame.henselian

namespace Frame
variable (W : Frame p) {U V : Subgroup SplitCoord}

lemma integral_unit {k : ℤ} (hk : ¬(p:ℤ) ∣ k) : IsUnit (k:ℤ_[p]) := by
  apply Pairing.unit_of_residue
  rwa [map_intCast,Ne,CharP.intCast_eq_zero_iff (ZMod p) p]

lemma nonzero (k : ℤ_[p]ˣ) : residueUnit W.I (W.inc k.val) := by
  let _ := Ideal.Quotient.field W.I
  exact (k.isUnit.map ((Ideal.Quotient.mk W.I).comp W.inc)).ne_zero

lemma at_unit (odd : Odd p) (k : ℤ_[p]ˣ)
    (eval : W.T.coords.SplitEvaluation W.T.σ W.T.marked W.T.other (W.inc k.val) U) :
    TraceModel W.T (W.inc k.val) U := by
  refine ⟨eval,?_,?_⟩
  · rw [mul_assoc,mul_assoc,← mul_assoc W.T.marked]
    exact unit_mul (W.nonzero k) W.simple
  · obtain ⟨t,ht,e⟩ := quadratic_unit_lift odd W.inc W.res W.residueDegree W.compat W.T.odd k
    rw [e,pow_two,W.T.coords.mul _ _ ht ht,sign_sq]

/-- Only evaluations of actual local points are required. -/
def Points (d : ℤ) (U : Subgroup SplitCoord) : Prop :=
  ∀ k : ℤ, d = (p:ℤ)*k →
    W.T.coords.SplitEvaluation W.T.σ W.T.marked W.T.other (k:W.R) U

lemma model {d : ℤ} (odd : Odd p) (hd : (p:ℤ) ∣ d) (ht : ¬(p:ℤ)^2 ∣ d)
    (ev : W.Points d U) : ∃ k : ℤ_[p]ˣ, TraceModel W.T (W.inc k.val) U := by
  obtain ⟨k,rfl⟩ := hd
  have hk : ¬(p:ℤ) ∣ k := by rintro ⟨t,rfl⟩; exact ht ⟨t,by ring⟩
  refine ⟨(integral_unit hk).unit,W.at_unit odd _ ?_⟩
  rw [IsUnit.unit_spec,map_intCast]
  exact ev k rfl

lemma transport (odd : Odd p) (k t : ℤ_[p]ˣ)
    (E : TraceModel W.T (W.inc k.val) U) (E' : TraceModel W.T (W.inc t.val) V)
    (uc : Nat.card U ≤ 4) (vc : Nat.card V ≤ 4)
    (wu : branchCoord ∈ U) (wv : branchCoord ∈ V)
    {i j : Bool} (tu : traceCoord i ∈ U) (tv : traceCoord j ∈ V)
    (bit : Bool) : (bit ^^ i) = (bit ^^ j) := by
  have neg : residueUnit W.I (-W.inc k.val) := by
    rw [residueUnit,map_neg,neg_ne_zero]; exact W.nonzero k
  have r := (factor_unit (factor_unit W.simple).1).1
  have he : W.inc k.val * W.inc (k⁻¹*t).val = W.inc t.val := by
    rw [← map_mul,← Units.val_mul,mul_inv_cancel_left]
  refine W.T.coords.rational_twist_diagonal odd W.inc W.res W.residueDegree W.compat
    W.T.σ W.T.marked W.T.other _ (k⁻¹*t) U V E.eval ?_ W.T.uniformizer_mem W.T.uniformizer_ne
    W.T.odd E.simple (unit_mul neg r) (unit_mul neg W.other) W.T.involution W.T.preservesUnit
    W.T.preservesSign E.scalarSquare W.T.markedSquare uc vc wu wv tu tv bit
  rw [he]
  exact E'.eval

end Frame
end
#print axioms Frame.model
#print axioms Frame.transport
end Seven.Tower.Curves
