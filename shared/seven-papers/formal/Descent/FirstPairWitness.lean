import Descent.FirstPairLifts

namespace Seven.Descent.FirstPair

open NumberField

noncomputable section

/-- Representatives from the recorded trace witnesses on B_941257. -/
def traceP := ((733 : O) - theta)^2 - 2*140^2
def traceQ := ((1327 : O) - theta)^2 - 2*255^2
def branch := -(941257 : O)*theta

def unitP := atRoot (-4832) (-5328) (-320) (-3776)
def unitQ := atRoot 34852 1178 25576 8502

theorem traceP_factor : traceP = gammaP * unitP := by
  apply RingOfIntegers.ext
  decide +kernel

theorem traceQ_factor : traceQ = mateQ * unitQ := by
  apply RingOfIntegers.ext
  decide +kernel

/-- The Q trace has odd valuation at the *other* prime. Multiplication by
    the branch exchanges the two valuation bits. The extra mateQ² is a square. -/
def adjustedQ := -(797 : O) * theta * unitQ

theorem change_Q_basis : branch * traceQ = gammaQ * adjustedQ * mateQ^2 := by
  rw [traceQ_factor,branch,adjustedQ,show (941257 : O) = 797 * (gammaQ * mateQ) by
    rw [productQ]; norm_num]
  ring

/-- The two factors left after removing the marked generator and any
    explicit square are nonzero square residues at *both* primes. -/
theorem unitP_values : P₀.map unitP = ⟨56,756⟩ ∧ P₁.map unitP = ⟨321,752⟩ := by
  simp only [unitP, Reduction.map_coord, P₀_z, P₁_z]
  decide +kernel

theorem unitQ_values : Q₀.map unitQ = ⟨2,926⟩ ∧ Q₁.map unitQ = ⟨798,484⟩ := by
  simp only [unitQ, Reduction.map_coord, Q₀_z, Q₁_z]
  decide +kernel

theorem adjustedQ_values : Q₀.map adjustedQ = ⟨454,213⟩ ∧ Q₁.map adjustedQ = ⟨607,510⟩ := by
  simp only [adjustedQ,map_mul,map_neg,map_ofNat,Q₀_values.1,Q₁_values.1,
    unitQ_values.1,unitQ_values.2]
  decide +kernel

theorem unitP_residue :
    SquareAt (principal gammaP) unitP ∧ SquareAt (principal mateP) unitP := by
  rw [P₀.square_iff,P₁.square_iff,unitP_values.1,unitP_values.2]
  exact ⟨⟨⟨113,356⟩,by decide +kernel⟩,⟨⟨204,205⟩,by decide +kernel⟩⟩

theorem adjustedQ_residue :
    SquareAt (principal gammaQ) adjustedQ ∧ SquareAt (principal mateQ) adjustedQ := by
  rw [Q₀.square_iff,Q₁.square_iff,adjustedQ_values.1,adjustedQ_values.2]
  exact ⟨⟨⟨362,612⟩,by decide +kernel⟩,⟨⟨140,44⟩,by decide +kernel⟩⟩

theorem unitP_lift :
    LocalSquare (principal gammaP) unitP ∧ LocalSquare (principal mateP) unitP := by
  rw [P₀.lift_iff (by decide +kernel) (by rw [unitP_values.1]; decide +kernel),
    P₁.lift_iff (by decide +kernel) (by rw [unitP_values.2]; decide +kernel)]
  exact unitP_residue

theorem adjustedQ_lift :
    LocalSquare (principal gammaQ) adjustedQ ∧ LocalSquare (principal mateQ) adjustedQ := by
  rw [Q₀.lift_iff (by decide +kernel) (by rw [adjustedQ_values.1]; decide +kernel),
    Q₁.lift_iff (by decide +kernel) (by rw [adjustedQ_values.2]; decide +kernel)]
  exact adjustedQ_residue

/-- The explicit products tested in profiles(), for both primes over each p. -/
theorem gammaP_passes (I : Ideal O) (hi : I.IsPrime) (hp : (797 : O) ∈ I) :
    LocalSquare I (gammaP * traceP) := by
  have hu : LocalSquare I unitP := by
    rcases (primesP I).mp ⟨hi,hp⟩ with rfl|rfl
    · exact unitP_lift.1
    · exact unitP_lift.2
  rw [traceP_factor,← mul_assoc,← sq,LocalSquare,map_mul,map_pow]
  exact (IsSquare.sq _).mul hu

theorem gammaQ_passes (I : Ideal O) (hi : I.IsPrime) (hp : (1181 : O) ∈ I) :
    LocalSquare I (gammaQ * (branch * traceQ)) := by
  have hu : LocalSquare I adjustedQ := by
    rcases (primesQ I).mp ⟨hi,hp⟩ with rfl|rfl
    · exact adjustedQ_lift.1
    · exact adjustedQ_lift.2
  rw [change_Q_basis,← mul_assoc,← mul_assoc,← sq,LocalSquare,map_mul,map_mul,map_pow,map_pow]
  exact ((IsSquare.sq _).mul hu).mul (IsSquare.sq _)

/-- Unit ratios in the marked residue fields. With L_Q = W * traceQ, its
    marked quotient L_Q / γ_Q includes the nonzero square mateQ². -/
def ratioP := unitP
def ratioQ := adjustedQ * mateQ^2

theorem ratios :
    traceP = gammaP * ratioP ∧ branch * traceQ = gammaQ * ratioQ ∧
    ratioP ∉ principal gammaP ∧ ratioQ ∉ principal gammaQ := by
  refine ⟨traceP_factor, by rw [change_Q_basis,ratioQ,mul_assoc],?_,?_⟩
  · rw [P₀.nonzero_iff,ratioP,unitP_values.1]
    decide +kernel
  · rw [Q₀.nonzero_iff,ratioQ,map_mul,map_pow,adjustedQ_values.1,Q₀_values.2.2.2]
    decide +kernel

theorem self_bits :
    bit (principal gammaP) ratioP = false ∧ bit (principal gammaQ) ratioQ = false := by
  have hp : SquareAt (principal gammaP) ratioP := unitP_residue.1
  have hq : SquareAt (principal gammaQ) ratioQ := by
    rw [ratioQ,SquareAt,map_mul,map_pow]
    exact IsSquare.mul adjustedQ_residue.1 (IsSquare.sq _)
  simp [bit,hp,hq]

end
end Seven.Descent.FirstPair
