import Tower.PairingGoodCorrection
import Tower.PairingGoodAP

namespace Seven.Tower.Pairing
open RationalSites LocalBrauerComparison
noncomputable section

namespace PairSeed.GoodQuadratic
variable {p : ℕ} [hp : Fact p.Prime] {s : PairSeed} (T : s.GoodQuadratic p)

theorem common_bits (ho : ¬ p ∣ s.supportProduct) (hn : ¬ s.SplitAt (finitePlace p hp.out)) :
    ∀ g, (s.localBits (finitePlace p hp.out) g).1 = (s.localBits (finitePlace p hp.out) g).2 := by
  rcases s.outside_characters ho with l|r|e
  · exact (hn (Or.inl l)).elim
  · exact (hn (Or.inr r)).elim
  · exact e

/-- Given a unit value at the two nonidentity arguments, the cocycle
identity forces it to be fixed. This yields the actual normalized
integral representative required by `GoodRows`. -/
theorem integralCups_of_unit {B : RelativeBrauer} (F : LocalBrauerComparison B)
    (hn : ¬ s.SplitAt (finitePlace p hp.out)) (z : T.IntQuadˣ)
    (u : B.Br (finitePlace p hp.out))
    (hC : IsMultiplicativeCocycle (finitePlace p hp.out)
      (commonQuadraticCochain (finitePlace p hp.out) (s.localB (finitePlace p hp.out)) (T.intEmbedding z)))
    (hrep : F.represents (finitePlace p hp.out)
      (commonQuadraticCochain (finitePlace p hp.out) (s.localB (finitePlace p hp.out)) (T.intEmbedding z)) u) :
    Nonempty (IntegralCups F p u) := by
  let v := finitePlace p hp.out
  have hb (g : LocalGalois v) : (s.localBits v g).2 = localBit v (s.localB v) g := s.localB_bit v g
  have hnot : ¬ ∀ g, (s.localBits v g).2 = false := fun h => hn (Or.inr h)
  obtain ⟨τ,hτ⟩ : ∃ g, (s.localBits v g).2 = true := by
    by_contra! h
    exact hnot (fun g => Bool.eq_false_iff.mpr (h g))
  have hττ : (s.localBits v (τ*τ)).2 = false := by rw [s.localBits_mul]; simp [xor,hτ]
  have h₁ : localBit (finitePlace p hp.out) (s.localB (finitePlace p hp.out)) τ = true :=
    (hb τ).symm.trans hτ
  have h₂ : localBit (finitePlace p hp.out) (s.localB (finitePlace p hp.out)) (τ*τ) = false :=
    (hb (τ*τ)).symm.trans hττ
  have h := hC τ τ τ
  simp [commonQuadraticCochain,h₁,h₂] at h
  have hs : star (z : T.IntQuad) = z := by
    apply T.intEmbedding_injective
    have hact := T.intEmbedding_action τ (z : T.IntQuad)
    have hτ' : (s.localBits (finitePlace p hp.out) τ).2 = true := hτ
    simpa [hτ'] using hact.symm.trans h
  let f (a b : Bool) : T.IntQuadˣ := if a && b then z else 1
  refine ⟨⟨T.radicand,T.rightUnit.isUnit,s.localB v,T.embedding_square,T.intEmbedding,
    T.intEmbedding_scalar,f,fun b => by cases b <;> simp [f],?_,?_⟩⟩
  · intro a b c
    cases a <;> cases b <;> cases c <;> simp [f,hs,Units.val_one]
  · convert hrep using 1
    funext g h
    have ef (a b : Bool) : T.intEmbedding (f a b) = if a && b then T.intEmbedding z else 1 := by
      cases a <;> cases b <;> simp [f]
    exact ef _ _

end PairSeed.GoodQuadratic

#print axioms PairSeed.GoodQuadratic.integralCups_of_unit
end
end Seven.Tower.Pairing
