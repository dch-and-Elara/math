import Tower.NormReviewCompletions
import Tower.CurveConsequences

open NumberField
namespace Seven.Tower.NormReview
open Primes Primes.Data Jacobian Compare RationalSites Seven.Characters Seven.Tower.Norm
noncomputable section
attribute [local instance] Primes.Data.normNumberField Primes.Data.normGalois
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

abbrev subfield {D : Data} {n : ℕ} (E : Proper D n) : IntermediateField ℚ L := IntermediateField.lift E.val

instance subfieldNumberField {D : Data} {n : ℕ} (E : Proper D n) : NumberField (subfield E) := by
  let incl := IntermediateField.inclusion (IntermediateField.lift_le E.val)
  have : FiniteDimensional ℚ (subfield E) := FiniteDimensional.of_injective incl.toLinearMap incl.injective
  exact NumberField.of_module_finite ℚ _

theorem subfieldGalois {D : Data} {n : ℕ} (avoid : ¬ D.good 85121) (E : Proper D n) :
    IsGalois ℚ (subfield E) := by
  let G := D.galoisCube avoid n
  let _ : IsAbelianGalois ℚ (D.K n) := {
    is_comm.comm x y := G.injective (by simpa only [map_mul] using mul_comm (G x) (G y)) }
  exact (IsAbelianGalois.of_algHom (IntermediateField.inclusion (IntermediateField.lift_le E.val))).toIsGalois

abbrev FieldSha (E : IntermediateField ℚ L) [NumberField E] := ((fieldPresentation E).coeff 1).Classes

variable (D : Data) (n : ℕ) (avoid : ¬ D.good 85121)

def topComparison (abs : RationalCompletions) : Sha2 D avoid n ≃+ FieldSha (D.K n) :=
  fieldClasses (coords D n avoid) (fun g => show g ∈ (coords D n avoid).H ↔ _ by rw [Jacobian.fixed]) abs

private theorem subfield_fixed (E : Proper D n) (g : Absolute) :
    (subgroup D n avoid E).π g = 0 ↔ g ∈ (subfield E).fixingSubgroup := by
  change g ∈ (subgroup D n avoid E).H ↔ _
  rw [subgroup_iff,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact h y hy
  · exact fun h x hx => h x.val ((IntermediateField.mem_lift x).mpr hx)

def subfieldComparison (abs : RationalCompletions) (E : Proper D n) :
    (subgroup D n avoid E).onField.Classes ≃+ FieldSha (subfield E) :=
  let _ := subfieldGalois avoid E
  fieldClasses _ (subfield_fixed D n avoid E) abs

/-- Restrict classes from a true number field with one local condition per place. -/
def fieldRestrict (abs : RationalCompletions) (E : Proper D n) :
    FieldSha (subfield E) →+ FieldSha (D.K n) :=
  (topComparison D n avoid abs).toAddMonoidHom.comp
    ((restrictFrom D n avoid E).comp (subfieldComparison D n avoid abs E).symm.toAddMonoidHom)

/-- On representatives the map is the ordinary restriction of a crossed homomorphism. -/
theorem fieldRestrict_representative (abs : RationalCompletions) (E : Proper D n)
    (z : ((fieldPresentation (subfield E)).coeff 1).cycles) :
    ∃ w : ((fieldPresentation (D.K n)).coeff 1).cycles,
      (∀ (g : (D.K n).fixingSubgroup) (t : (subfield E).fixingSubgroup),
        g.val = t.val → w.val g = z.val t) ∧
      fieldRestrict D n avoid abs E (((fieldPresentation (subfield E)).coeff 1).cls z) =
        ((fieldPresentation (D.K n)).coeff 1).cls w := by
  let _ := subfieldGalois avoid E
  obtain ⟨a,ha,ea⟩ := fieldClasses_inverse_representative _ (subfield_fixed D n avoid E) abs z
  obtain ⟨b,hb,eb⟩ := restriction_agrees D n avoid E a
  obtain ⟨w,hw,ew⟩ := fieldClasses_representative (coords D n avoid)
    (fun g => show g ∈ (coords D n avoid).H ↔ _ by rw [Jacobian.fixed]) abs b
  refine ⟨w,fun g t h => ?_,?_⟩
  · let g' : (coords D n avoid).H := ⟨g.val,by rw [Jacobian.fixed]; exact g.property⟩
    let t' : (subgroup D n avoid E).H := ⟨t.val,(subfield_fixed D n avoid E _).mpr t.property⟩
    exact (hw g' g rfl).symm.trans ((hb g' t' h).trans (ha t' t rfl))
  · change topComparison D n avoid abs (restrictFrom D n avoid E
      ((subfieldComparison D n avoid abs E).symm (((fieldPresentation (subfield E)).coeff 1).cls z))) = _
    rw [show (subfieldComparison D n avoid abs E).symm (((fieldPresentation (subfield E)).coeff 1).cls z) =
      (subgroup D n avoid E).onField.cls a from ea,eb]
    exact ew

def fieldOld (abs : RationalCompletions) : AddSubgroup (FieldSha (D.K n)) :=
  ⨆ E : Proper D n, (fieldRestrict D n avoid abs E).range

theorem map_old (abs : RationalCompletions) :
    (fromSubfields D n avoid).map (topComparison D n avoid abs).toAddMonoidHom = fieldOld D n avoid abs := by
  unfold fromSubfields fieldOld
  rw [AddSubgroup.map_iSup]
  congr 1
  funext E
  ext x
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    refine ⟨subfieldComparison D n avoid abs E z,?_⟩
    change topComparison D n avoid abs (restrictFrom D n avoid E
      ((subfieldComparison D n avoid abs E).symm (subfieldComparison D n avoid abs E z))) = _
    rw [AddEquiv.symm_apply_apply]
    rfl
  · rintro ⟨z,rfl⟩
    exact ⟨_,⟨(subfieldComparison D n avoid abs E).symm z,rfl⟩,rfl⟩

def FieldConclusion (abs : RationalCompletions) (m : ℕ) (D : Data) (avoid : ¬ D.good 85121) : Prop :=
  let T := FieldSha (D.K (m+2))
  Module.finrank ℚ (D.K (m+2)) = 2^(m+2) ∧
    Module.rank ℤ ↥(rationalOver (D.K (m+2))) = 0 ∧
    Nat.card T = 2^((8*(m+2)-6)*2^m+8) ∧
    (∀ t : T, (2^(m+4) : ℕ) • t = 0) ∧
    Nonempty ((nsmulAddMonoidHom (α := T) (2^(m+3))).range ≃+ (Height.Bit × Height.Bit)) ∧
    ∃ t : T, addOrderOf t = 2^(m+4) ∧ t ∉ fieldOld D (m+2) avoid abs

theorem fieldConclusion (abs : RationalCompletions) (m : ℕ) (H : Conclusion D avoid m) :
    FieldConclusion abs m D avoid := by
  let e := topComparison D (m+2) avoid abs
  obtain ⟨degree,rank,card,kill,⟨top⟩,x,hx,old⟩ := H
  refine ⟨degree,rank,(Nat.card_congr e.toEquiv).symm.trans card,?_,
    ⟨(multipleEquiv e (2^(m+3))).symm.trans top⟩,e x,(e.addOrderOf_eq x).trans hx,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [← map_nsmul,kill,map_zero]
  · intro h
    rw [← map_old D (m+2) avoid abs] at h
    obtain ⟨y,hy,h⟩ := h
    exact old (e.injective h ▸ hy)

theorem field_unbounded (abs : RationalCompletions) (H : ∀ m, Conclusion D avoid m) (lower : ℕ) :
    ∃ (m : ℕ) (x : FieldSha (D.K (m+2))),
      Module.rank ℤ ↥(rationalOver (D.K (m+2))) = 0 ∧
      lower < addOrderOf x ∧ addOrderOf x = 4 * Module.finrank ℚ (D.K (m+2)) ∧
      x ∉ fieldOld D (m+2) avoid abs := by
  obtain ⟨m,x,rank,lt,order,old⟩ := Curves.unbounded H lower
  let e := topComparison D (m+2) avoid abs
  refine ⟨m,e x,rank,by rw [e.addOrderOf_eq]; exact lt,(e.addOrderOf_eq x).trans order,?_⟩
  intro h
  rw [← map_old D (m+2) avoid abs] at h
  obtain ⟨y,hy,h⟩ := h
  exact old (e.injective h ▸ hy)

end
#print axioms fieldRestrict_representative
#print axioms fieldConclusion
#print axioms field_unbounded
end Seven.Tower.NormReview
