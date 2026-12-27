import Descent.FirstPairOrder
import Tower.Local

namespace Seven.Descent.FirstPair

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : O}

open Classical in
def chi (a : k p) : Bool := decide (¬ IsSquare a)

theorem chi_map (f : Reduction p g) (x : O) : chi (f.map x) = bit (principal g) x := by
  by_cases h : SquareAt (principal g) x
  · simp [chi,bit,h,(f.square_iff x).mp h]
  · simp [chi,bit,h,mt (f.square_iff x).mpr h]

theorem bit_false (I : Ideal O) (x : O) : bit I x = false ↔ SquareAt I x := by
  by_cases h : SquareAt I x <;> simp [bit,h]

theorem bit_true (I : Ideal O) (x : O) : bit I x = true ↔ ¬SquareAt I x := by
  by_cases h : SquareAt I x <;> simp [bit,h]

theorem branch_bits :
    bit (principal gammaP) branchP = false ∧ bit (principal mateP) branchP = true ∧
    bit (principal gammaQ) branchQ = false ∧ bit (principal mateQ) branchQ = true := by
  simp only [bit_false,bit_true,
    P₀.square_iff,P₁.square_iff,Q₀.square_iff,Q₁.square_iff,
    branchP,branchQ,map_mul,map_neg,map_ofNat,P₀_values.1,P₁_values.1,Q₀_values.1,Q₁_values.1]
  exact ⟨⟨⟨180,220⟩,by decide +kernel⟩,nonsquare_of_norm _ (by decide +kernel) (by decide +kernel),
    ⟨⟨453,796⟩,by decide +kernel⟩,nonsquare_of_norm _ (by decide +kernel) (by decide +kernel)⟩

/-- Remove the square mateQ² before computing the other unit bit. -/
def LP := traceP
def LQ := gammaQ * adjustedQ

theorem L_factors : LP = gammaP*unitP ∧ LQ = gammaQ*adjustedQ ∧
    branch*traceQ = LQ*mateQ^2 := ⟨traceP_factor,rfl,change_Q_basis⟩

theorem L_order :
    Once gammaP LP ∧ LP ∉ principal mateP ∧ Once gammaQ LQ ∧ LQ ∉ principal mateQ := by
  refine ⟨trace_order.1,trace_order.2.1,⟨adjustedQ,rfl,?_⟩,?_⟩
  · rw [Q₀.nonzero_iff,adjustedQ_values.1]; decide +kernel
  · rw [Q₁.nonzero_iff,LQ,map_mul,Q₁_values.2.2.2,adjustedQ_values.2]; decide +kernel

theorem mates :
    P₀.map mateP ≠ 0 ∧ IsSquare (P₀.map mateP) ∧ IsSquare (P₁.map gammaP) ∧
    Q₀.map mateQ ≠ 0 ∧ IsSquare (Q₀.map mateQ) ∧ IsSquare (Q₁.map gammaQ) := by
  rw [P₀_values.2.2.2,P₁_values.2.2.2,Q₀_values.2.2.2,Q₁_values.2.2.2]
  have hp : IsSquare (⟨779,772⟩ : k 797) := ⟨⟨213,144⟩,by decide +kernel⟩
  have hq : IsSquare (⟨72,9⟩ : k 1181) := ⟨⟨334,663⟩,by decide +kernel⟩
  exact ⟨by decide +kernel,hp,hp,by decide +kernel,hq,hq⟩

/-- With the rational uniformizer p = γ * mate, the marked units of γ and
    L = γ*u reduce to 1/mate and u/mate. At the other prime they reduce directly. -/
theorem gamma_units :
    chi (P₀.map mateP)⁻¹ = false ∧ chi (P₁.map gammaP) = false ∧
    chi (Q₀.map mateQ)⁻¹ = false ∧ chi (Q₁.map gammaQ) = false := by
  obtain ⟨_,hp,hp',_,hq,hq'⟩ := mates
  simp [chi,hp,hp',hq,hq']

theorem L_units :
    chi (P₀.map unitP / P₀.map mateP) = false ∧ chi (P₁.map LP) = false ∧
    chi (Q₀.map adjustedQ / Q₀.map mateQ) = false ∧ chi (Q₁.map LQ) = false := by
  obtain ⟨_,hp,hp',_,hq,hq'⟩ := mates
  have u := (P₀.square_iff _).mp unitP_residue.1
  have u' := (P₁.square_iff _).mp unitP_residue.2
  have v := (Q₀.square_iff _).mp adjustedQ_residue.1
  have v' := (Q₁.square_iff _).mp adjustedQ_residue.2
  simp only [chi,decide_eq_false_iff_not,not_not,L_factors.1,L_factors.2.1,map_mul]
  exact ⟨u.div hp,hp'.mul u',v.div hq,hq'.mul v'⟩

/-- γ/L in the marked fields, here using the unshortened L_Q = branch*traceQ. -/
theorem lambda_bits :
    chi (P₀.map ratioP)⁻¹ = false ∧ chi (Q₀.map ratioQ)⁻¹ = false := by
  have hp := (chi_map P₀ _).trans self_bits.1
  have hq := (chi_map Q₀ _).trans self_bits.2
  simpa [chi] using And.intro hp hq

/-- Two rows of tower-proof.md (1), with the actual normalized marked units. -/
theorem seed_rows (a b c d eP eQ xP xQ : Bool) :
    (Seven.Tower.rowTest a b eP xP (chi (P₀.map mateP)⁻¹)
      (chi (P₀.map unitP / P₀.map mateP)) (xQ && bit (principal gammaP) gammaQ) ∧
     Seven.Tower.rowTest c d eQ xQ (chi (Q₀.map mateQ)⁻¹)
      (chi (Q₀.map adjustedQ / Q₀.map mateQ)) (xP && bit (principal gammaQ) gammaP)) ↔
    (eP = (a ^^ b) ∧ xQ = a) ∧ (eQ = (c ^^ d) ∧ xP = c) := by
  rw [Seven.Tower.two_local_rows,Seven.Tower.two_local_rows,
    gamma_units.1,gamma_units.2.2.1,L_units.1,L_units.2.2.1,profile_bits.1,profile_bits.2.1]
  have flip (m n : Bool) : (m ^^ n) = false ↔ n = m := by cases m <;> cases n <;> decide
  simp only [Bool.and_false,Bool.xor_false,Bool.and_true,flip]

end
end Seven.Descent.FirstPair
