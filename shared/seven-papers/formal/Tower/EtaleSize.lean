import Tower.LocalCone
import Descent.GlobalKummer

namespace Seven.Tower.Ambient
open Seven.Descent Seven.Descent.Global Seven.Tower.RationalSites
noncomputable section

/-- The local index in the odd-degree Kummer formula: the real component
count, or the number of factors over Qp with the dyadic dimension term. -/
def localDim (a : Side) (p : ℕ) : ℕ :=
  if p = 0 then Nat.card (K a →+* ℝ) / 2
  else Nat.card {I : Ideal (O a) // I.IsPrime ∧ (p : O a) ∈ I} + if p = 2 then 2 else 0

lemma localDim_eq (a : Side) (v : RecordedPlace) :
    localDim a v.val.val = dimension a v.val.val := by
  unfold localDim dimension
  by_cases h : v.val.val = 0
  · rw [if_pos h,if_pos h,real_root_count]
  · rw [if_neg h,if_neg h,finite_factor_count _ (v.property.resolve_left h)]

variable {C : Norm.Coeff rational} {a : Side} (v : RecordedPlace)

def localChart
    (e : LocalH C (place v.val) ≃+ Additive (Fibre a v.val.val))
    (size : (twice (LocalPts C (place v.val))).range.index = 2^localDim a v.val.val) :
    KummerAt a v.val.val (obstruction C (place v.val)) where
  Points := LocalPts C (place v.val)
  H := LocalH C (place v.val)
  connecting := connectLocal C (place v.val)
  forget := forgetLocal C (place v.val)
  coordinate := e.toAddMonoidHom
  coordinate_injective := e.injective
  exactness := local_middle C (place v.val)
  dimension_equiv := by
    let E := (QuotientAddGroup.quotientKerEquivRange (connectLocal C (place v.val))).toEquiv.symm
    have h : Nat.card (connectLocal C (place v.val)).range = 2^dimension a v.val.val := by
      rw [Nat.card_congr E]
      change (connectLocal C (place v.val)).ker.index = _
      rw [local_kernel,size,localDim_eq]
    let _ : Finite (connectLocal C (place v.val)).range :=
      Nat.finite_of_card_ne_zero (h.trans_ne (by positivity))
    let _ := Fintype.ofFinite (connectLocal C (place v.val)).range
    exact Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,h])

end
#print axioms localChart
end Seven.Tower.Ambient
