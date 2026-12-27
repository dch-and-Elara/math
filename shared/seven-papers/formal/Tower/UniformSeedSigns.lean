import Tower.UniformCorrection
import Tower.UniformCompletion
import Tower.UniformCharacters
import Tower.NormFuture

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.SignAction NumberField
noncomputable section

def seedPlace (c : Bool) : Place .B := by
  refine ⟨initial c,?_⟩
  have nz : (initial c : FirstPair.O) ≠ 0 := by
    cases c
    · exact FirstPair.generators_ne_zero.1
    · exact FirstPair.generators_ne_zero.2.2.1
  apply (Ideal.span_singleton_prime nz).mp
  cases c
  · exact FirstPair.P₀.maximal.isPrime
  · exact FirstPair.Q₀.maximal.isPrime

def seedMark (c : Bool) : Class .B →* Sign :=
  (MonoidHom.snd _ _).comp (localizationCoordinates (seedPlace c) (completionGenerator (seedPlace c)))

lemma seedMark_residue (c : Bool) (x : O .B) (hx : ¬initial c ∣ x) :
    seedMark c (image x) = tok (nonsquare (FirstPair.principal (initial c)) x) :=
  congrArg Prod.snd (coordinate_unit (seedPlace c) (completionGenerator (seedPlace c)) x hx)

lemma seedMark_correction (c : Bool) : seedMark c correction.val = 1 := by
  have nd : ¬ initial c ∣ correctionInt := fun h =>
    (seedPlace c).prime.not_isUnit (isUnit_of_dvd_unit h correction_unit)
  rw [show correction.val = image correctionInt from rfl,seedMark_residue c _ nd]
  cases c
  · simp [nonsquare,initial,correctionInt,FirstPair.y_marked.2.1]
  · simp [nonsquare,initial,correctionInt,FirstPair.y_marked.2.2.2]

lemma seedMark_branch_value (c : Bool) (τ : ℤ) (nd : ¬(seed c:ℤ) ∣ τ^4*297) :
    seedMark c (branchClass τ) = 1 := by
  have norm : Algebra.norm ℤ (branchInt τ) = τ^4*297 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int,branch_norm]
    push_cast
    rfl
  have hu : ¬ initial c ∣ branchInt τ := fun h =>
    nd (norm ▸ divisibility_norm (Fixed.seed_prime c) (seedPlace c).prime
      (by
        cases c
        · exact ⟨FirstPair.mateP,FirstPair.productP.symm⟩
        · exact ⟨FirstPair.mateQ,FirstPair.productQ.symm⟩) h)
  rw [branchClass,seedMark_residue c _ hu]
  have squares : FirstPair.SquareAt (FirstPair.principal (initial c)) (branchInt τ) := by
    have shape : branchInt τ = ((-τ : ℤ) : FirstPair.O) * FirstPair.theta := by
      change -(τ:FirstPair.O)*FirstPair.theta = _
      rw [Int.cast_neg]
    rw [shape]
    cases c
    · change FirstPair.SquareAt (FirstPair.principal FirstPair.gammaP) _
      rw [FirstPair.P₀.square_iff,map_mul,map_intCast]
      have h := Norm.quadratic_square (p:=797) (by decide)
        (algebraMap (ZMod 797) (FirstPair.k 797)) (FirstPair.residue_card 797) ((-τ:ℤ) : ZMod 797)
      rw [map_intCast] at h
      exact h.mul
        ((FirstPair.P₀.square_iff _).mp FirstPair.theta_marks.1)
    · change FirstPair.SquareAt (FirstPair.principal FirstPair.gammaQ) _
      rw [FirstPair.Q₀.square_iff,map_mul,map_intCast]
      have h := Norm.quadratic_square (p:=1181) (by decide)
        (algebraMap (ZMod 1181) (FirstPair.k 1181)) (FirstPair.residue_card 1181) ((-τ:ℤ) : ZMod 1181)
      rw [map_intCast] at h
      exact h.mul
        ((FirstPair.Q₀.square_iff _).mp FirstPair.theta_marks.2.2.1)
  simp [nonsquare,squares]

theorem seedMark_branch (u v c : Bool) :
    seedMark c (branchClass (baseTwist u v)) = 1 :=
  seedMark_branch_value c _ (by cases u <;> cases v <;> cases c <;> decide +kernel)

#print axioms seedMark_branch
#print axioms seedMark_correction
end
end Seven.Tower.Uniform
