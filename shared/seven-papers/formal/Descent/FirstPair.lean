import Descent.FirstPairModel
import Descent.FirstPairArchive
import Descent.FirstPairCompletion

/-! The initial pair in tower.py, profiles(). The field used at I is the
fraction field of the I-adic completion of the full ring of integers. -/

namespace Seven.Descent.FirstPair

noncomputable section

theorem generators_ne_zero :
    gammaP ≠ 0 ∧ mateP ≠ 0 ∧ gammaQ ≠ 0 ∧ mateQ ≠ 0 := by
  have hp : gammaP * mateP ≠ 0 := by rw [productP]; norm_num
  have hq : gammaQ * mateQ ≠ 0 := by rw [productQ]; norm_num
  exact ⟨left_ne_zero_of_mul hp,right_ne_zero_of_mul hp,
    left_ne_zero_of_mul hq,right_ne_zero_of_mul hq⟩

theorem first_pair_fields (I : Ideal O) (hi : I.IsPrime) (hv : (797 : O) ∈ I ∨ (1181 : O) ∈ I) :
    IsDomain (completeAt I) ∧ ∀ x, FieldSquare I x ↔ LocalSquare I x := by
  obtain ⟨a,b,c,d⟩ := generators_ne_zero
  rcases hv with hp|hq
  · rcases (primesP I).mp ⟨hi,hp⟩ with rfl|rfl
    · exact ⟨completion_domain a P₀.maximal,field_iff a P₀.maximal⟩
    · exact ⟨completion_domain b P₁.maximal,field_iff b P₁.maximal⟩
  · rcases (primesQ I).mp ⟨hi,hq⟩ with rfl|rfl
    · exact ⟨completion_domain c Q₀.maximal,field_iff c Q₀.maximal⟩
    · exact ⟨completion_domain d Q₁.maximal,field_iff d Q₁.maximal⟩

theorem profilesP (I : Ideal O) (hi : I.IsPrime) (hp : (797 : O) ∈ I) :
    (FieldSquare I theta ↔ I = principal gammaP) ∧
    FieldSquare I y ∧ ¬FieldSquare I gammaQ := by
  have he := (first_pair_fields I hi (.inl hp)).2
  rw [he,he,he]
  rcases (primesP I).mp ⟨hi,hp⟩ with rfl|rfl
  · exact ⟨iff_of_true local_theta.1 rfl,local_correction.1,local_cross.1⟩
  · refine ⟨iff_of_false local_theta.2.1 (Ne.symm distinct_primes.1),?_,local_cross.2.1⟩
    rw [P₁.lift_iff (by decide +kernel) (by rw [P₁_values.2.1]; decide +kernel),
      P₁.square_iff,P₁_values.2.1,← P₀_values.2.1,← P₀.square_iff]
    exact y_marked.2.1

theorem profilesQ (I : Ideal O) (hi : I.IsPrime) (hp : (1181 : O) ∈ I) :
    (FieldSquare I theta ↔ I = principal gammaQ) ∧
    FieldSquare I y ∧ ¬FieldSquare I gammaP := by
  have he := (first_pair_fields I hi (.inr hp)).2
  rw [he,he,he]
  rcases (primesQ I).mp ⟨hi,hp⟩ with rfl|rfl
  · exact ⟨iff_of_true local_theta.2.2.1 rfl,local_correction.2,local_cross.2.2.1⟩
  · refine ⟨iff_of_false local_theta.2.2.2 (Ne.symm distinct_primes.2),?_,local_cross.2.2.2⟩
    rw [Q₁.lift_iff (by decide +kernel) (by rw [Q₁_values.2.1]; decide +kernel),
      Q₁.square_iff,Q₁_values.2.1,← Q₀_values.2.1,← Q₀.square_iff]
    exact y_marked.2.2.2

theorem unique_products (i j : Bool) :
    ((∀ I : Ideal O, I.IsPrime → (797 : O) ∈ I →
        FieldSquare I (gammaP * choiceProduct traceP i j)) ↔ i = false ∧ j = true) ∧
    ((∀ I : Ideal O, I.IsPrime → (1181 : O) ∈ I →
        FieldSquare I (gammaQ * choiceProduct traceQ i j)) ↔ i = true ∧ j = true) := by
  rw [← uniqueP,← uniqueQ]
  constructor
  · exact forall_congr' fun I => forall_congr' fun hi => forall_congr' fun hv =>
      (first_pair_fields I hi (.inl hv)).2 _
  · exact forall_congr' fun I => forall_congr' fun hi => forall_congr' fun hv =>
      (first_pair_fields I hi (.inr hv)).2 _

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩

theorem old_twist_square : IsSquare (941257 : ℝ) ∧ IsSquare (941257 : ℤ_[2]) ∧
    IsSquare (941257 : ℤ_[3]) ∧ IsSquare (941257 : ℤ_[11]) ∧ IsSquare (941257 : ℤ_[71]) := by
  refine ⟨⟨Real.sqrt _,(Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 941257)).symm⟩,?_,?_,?_,?_⟩
  · simpa using Padic.scalar_two 941257 1 (by decide) (by decide)
  · simpa using Padic.scalar_odd 3 941257 1 (by decide) (by decide) (by decide)
  · simpa using Padic.scalar_odd 11 941257 3 (by decide) (by decide) (by decide)
  · simpa using Padic.scalar_odd 71 941257 9 (by decide) (by decide) (by decide)

#print axioms minpoly_root
#print axioms norm_gammaP
#print axioms norm_gammaQ
#print axioms norm_y
#print axioms norm_theta
#print axioms primesP
#print axioms primesQ
#print axioms profilesP
#print axioms profilesQ
#print axioms profile_bits
#print axioms branch_bits
#print axioms gamma_units
#print axioms L_units
#print axioms lambda_bits
#print axioms seed_rows
#print axioms unique_products
#print axioms archive_uniformizers
#print axioms archive_factors
#print axioms witness_points
#print axioms witness_representatives
#print axioms correction_columns
#print axioms old_corrections
#print axioms old_twist_square

end
end Seven.Descent.FirstPair
