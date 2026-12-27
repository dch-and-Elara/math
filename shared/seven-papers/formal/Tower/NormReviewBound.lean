import Tower.NormReviewSha

namespace Seven.Tower.NormReview
open Primes Primes.Data Jacobian Curves Compare RationalSites Seven.Characters Seven.Tower.Norm
noncomputable section
attribute [local instance] Primes.Data.normNumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
  {B : SignAction.FieldInputs N} {F : Uniform.PrimeFamily B} {m : ℕ}

theorem line_four (A : Rational F m) (T : Quadratic F.D m) (a : Cube (m+2))
    (x : line F.D m a) : (4 : ℕ) • x = 0 := by
  let H := (realize A T).family F.avoid
  let s := signs_of_good F.D (fun p hp => (F.arithmetic p hp).1) m
  let c := (RationalSites.compare F.D geometric F.avoid m).line a
  obtain ⟨y,rfl⟩ := c.surjective x
  rw [← map_nsmul,((H.inputs F.avoid s).character F.D a).four,map_zero]

/-- Any proper subfield has at most `m+1` independent characters.
The rational exponent bound four therefore gives this uniform bound. -/
theorem subfield_bound (abs : RationalCompletions) (A : Rational F m) (T : Quadratic F.D m)
    (E : Proper F.D (m+2)) (x : FieldSha (subfield E)) : (2^(m+3) : ℕ) • x = 0 := by
  let i := projection F.D (m+2) F.avoid E
  let U := subgroup F.D (m+2) F.avoid E
  let f := U.shapiro.trans (subfieldComparison F.D (m+2) F.avoid abs E)
  have four : ∀ a (x : (geometric.line (coords F.D (m+2) F.avoid).π a).Classes), (4 : ℕ) • x = 0 :=
    line_four A T
  obtain ⟨y,rfl⟩ := f.surjective x
  have hy : (2^(i.1.1.val + 2) : ℕ) • y = 0 :=
    (geometric.lower (coords F.D (m+2) F.avoid).π four i.1.2).bound y
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i.1.1.val + 2 ≤ m+3 from by
    have h := i.1.1.isLt
    omega)
  rw [hk,pow_add,mul_comm,mul_smul,← map_nsmul,hy,map_zero,smul_zero]

theorem fieldOld_bound (abs : RationalCompletions) (A : Rational F m) (T : Quadratic F.D m)
    (x : FieldSha (F.D.K (m+2))) (hx : x ∈ fieldOld F.D (m+2) F.avoid abs) :
    (2^(m+3) : ℕ) • x = 0 := by
  let f := nsmulAddMonoidHom (α := FieldSha (F.D.K (m+2))) (2^(m+3))
  have h : fieldOld F.D (m+2) F.avoid abs ≤ f.ker := by
    apply iSup_le
    intro E z hz
    obtain ⟨y,rfl⟩ := hz
    change (2^(m+3) : ℕ) • fieldRestrict F.D (m+2) F.avoid abs E y = 0
    rw [← map_nsmul,subfield_bound abs A T E,map_zero]
  exact h hx

end
#print axioms subfield_bound
#print axioms fieldOld_bound
end Seven.Tower.NormReview
