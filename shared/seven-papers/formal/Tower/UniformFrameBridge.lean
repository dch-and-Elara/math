import Tower.PacketFrame

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.Curves Seven.Tower.FixedField
noncomputable section

/-- Instantiate the batch's common frame at the marked completion.
The remaining field comparison identifies the other root and the
factorization of the untwisted quintic. -/
def markedPacketFrame {B : Built} (F : FullPrimeFamily B) {p : ℕ} (hp : F.family.D.good p)
    (σ : (markedCompletionPlace F hp).Ring ≃+* (markedCompletionPlace F hp).Ring)
    (inv : ∀ x, σ (σ x) = x) (other : (markedCompletionPlace F hp).Ring)
    (factor : (markedTraceFrame F hp σ inv other).polynomial =
      monicQuintic .B (1:(markedCompletionPlace F hp).Ring)) : @Frame p ⟨F.family.D.prime p hp⟩ := by
  let v := markedCompletionPlace F hp
  let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩
  let _ : (completionIdeal v).IsMaximal := completionIdeal_maximal v
  let _ : IsAdicComplete (completionIdeal v) v.Ring :=
    AdicCompletion.isAdicComplete_self (ideal v.g) (ideal v.g).fg_of_isNoetherianRing
  let _ := isLocalRing_of_isAdicComplete_maximal (completionIdeal v)
  let T := markedTraceFrame F hp σ inv other
  let dp : v.g ∣ (p:O .B) := (F.family.split p hp).left_dvd
  have sep := markedTraceSeparable F hp σ inv other factor
  refine {
    R := v.Ring
    I := completionIdeal v
    T := T
    uniformizer := map_natCast (intoRing v) p
    inc := scalarIntegers v p dp
    res := scalarResidue v p dp
    residueDegree := marked_completion_residue_card F hp
    compat := scalarResidue_commutes v p dp
    simple := ?_
    other := T.other_unit_of_separable sep }
  have one : residueUnit (completionIdeal v) (1:v.Ring) := by
    change Ideal.Quotient.mk (completionIdeal v) 1 ≠ 0
    rw [map_one]
    exact one_ne_zero
  simpa only [one_mul] using T.simple_of_separable one sep

#print axioms markedPacketFrame
end
end Seven.Tower.Uniform
