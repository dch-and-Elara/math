import Tower.CompareLocal
import Tower.CompareCoordinates
import Tower.CurveSteps
import Tower.Intrinsic

namespace Seven.Tower.Compare
open Seven.Tower.Norm Seven.Characters RationalSites Jacobian Primes.Data
noncomputable section
attribute [local instance] Primes.Data.normNumberField Primes.Data.normGalois
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable (D : Primes.Data) (avoid : ¬ D.good 85121)

private def absQuot (n : ℕ) (d : ℚ) :
    Quotient (rationalPresentation.coeff d) n :=
  rationalPresentation.quotient d (D.rho n) (D.rho_mul n avoid) (D.rho_lc n) (D.rho_onto n avoid)

private theorem absKernel (n : ℕ) (d : ℚ) :
    Presentation.Kernel (absQuot D avoid n d) (actualPresentation D n) where
  mem_iff g := by
    change g ∈ (Jacobian.coords D n avoid).H ↔ g ∈ (D.K n).fixingSubgroup
    rw [Jacobian.fixed D n avoid]
  lift s := ⟨s.val,rfl⟩
  upper _ := rfl

private def towerCompletions (n : ℕ) : CompletionFamily (D.K n) where
  F := placeField D n
  field := placeField_field D n
  algebra := placeField_algebra D n
  infiniteIso _ := ⟨AlgEquiv.refl⟩
  finiteIso _ := ⟨AlgEquiv.refl⟩

private theorem incl_extends (n : ℕ) :
    Extends (D.K n) (towerCompletions D n) (fun w => (placeIncl D n w).toRingHom) := by
  intro w x
  exact (placeIncl D n w).commutes x

private def absCoordinates (n : ℕ) (d : ℚ) :
    CoordinateIso (absQuot D avoid n d).W (RationalSites.model D geometric n d) := by
  cases n
  · exact emptyCoordinates (rationalPresentation.coeff d) (D.rho 0)
  · exact ⟨AddEquiv.refl _,fun _ => AddEquiv.refl _,fun _ _ => rfl,
      fun _ _ _ => rfl,fun _ _ => rfl⟩

def absoluteClasses (h : RationalCompletions) (n : ℕ) (d : ℚ) :
    (actual D n d).Classes ≃+ Jacobian.Sh D n d :=
  let H := absKernel D avoid n d
  let c := H.classes (h (D.K n) (towerCompletions D n) _ (incl_extends D n))
  (c.symm.trans (absQuot D avoid n d).shapiro.symm).trans (absCoordinates D avoid n d).classes

def absolutePoints (n : ℕ) (d : ℚ) :
    Coeff.fixedPoints (actual D n d).act ≃+ Jacobian.J D n d :=
  let H := absKernel D avoid n d
  (H.global.points.symm.trans (absQuot D avoid n d).pointsEquiv.symm).trans
    (absCoordinates D avoid n d).points

/-- Identify the actual untwisted group with the intrinsic group used in
the proper-subfield argument. -/
def intrinsicClasses (h : RationalCompletions) (n : ℕ) :
    (actual D n 1).Classes ≃+ Jacobian.Sha2 D avoid n := by
  let H := absKernel D avoid n 1
  let c := H.classes (h (D.K n) (towerCompletions D n) _ (incl_extends D n))
  have e : (absQuot D avoid n 1).W = (Jacobian.coords D n avoid).W := by
    change (twisted geometric 1).weil (D.rho n) = geometric.weil (D.rho n)
    rw [twisted_one]
  exact ((c.symm.trans (absQuot D avoid n 1).shapiro.symm).trans
    (RationalSites.classCongr e)).trans (Jacobian.coords D n avoid).shapiro

private theorem step_lc (n : ℕ) : IsLocallyConstant (D.stepSign n) := by
  classical
  let i : Fin (n+1) := Fin.last n
  let f : Cube (n+1) → Bool := fun x => decide (x i ≠ 0)
  have e : D.stepSign n = fun g : D.Gamma n => f (D.rho (n+1) g.val) := by
    funext g
    let t := g.val.restrictNormal (D.K (n+1))
    have ht : (t (D.z i)).val = g.val (D.radical n) :=
      AlgEquiv.restrictNormal_apply (D.K (n+1)) g.val (D.z i)
    have h : t (D.z i) = D.z i ↔ g.val (D.radical n) = D.radical n :=
      ⟨fun h => ht.symm.trans (congrArg Subtype.val h),fun h => Subtype.ext (ht.trans h)⟩
    change decide (g.val (D.radical n) ≠ D.radical n) = decide (D.signature t i ≠ 0)
    unfold Primes.Data.signature
    by_cases hg : t (D.z i) = D.z i
    · simp [hg,h.mp hg]
    · simpa [hg] using (mt h.mpr hg)
  rw [e]
  exact ((D.rho_lc (n+1)).comp f).comp_continuous continuous_subtypeVal

private def relQuot (n : ℕ) (d : ℚ) :
    Quotient ((actualPresentation D n).coeff d) 1 :=
  (actualPresentation D n).quotient d (fun g => stepVector (D.stepSign n g))
    (fun g h => by rw [D.sign_mul n avoid,stepVector_add])
    ((step_lc D n).comp stepVector)
    (fun i => by
      rcases cube_one_cases i with rfl | rfl
      · exact ⟨1,by simp [Primes.Data.stepSign,stepVector]⟩
      · obtain ⟨g,h⟩ := D.sign_nontrivial n avoid
        exact ⟨g,by simp [stepVector,h]⟩)

private theorem relKernel (n : ℕ) (d : ℚ) :
    Presentation.Kernel (relQuot D avoid n d) (actualPresentation D (n+1)) where
  mem_iff g := (stepVector_eq_zero (D.stepSign n g)).trans (D.sign_ker n g)
  lift s := by
    have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp s.property
    have hK : D.K n ≤ D.K (n+1) := Seven.Radicals.chain D.radical (Nat.le_succ n)
    exact ⟨⟨s.val,(IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      (fun x hx => h x (hK hx))⟩,rfl⟩
  upper _ := rfl

def relativeClasses (h : RelativeCompletions) (n : ℕ) (d : ℚ) :
    ((actual D n d).induced (D.stepSign n)).Classes ≃+ (actual D (n+1) d).Classes := by
  have hK : D.K n ≤ D.K (n+1) := Seven.Radicals.chain D.radical (Nat.le_succ n)
  let H := relKernel D avoid n d
  let c := H.classes (h (D.K n) (D.K (n+1)) hK (towerCompletions D n)
    (towerCompletions D (n+1)) _ _ (incl_extends D n)
    (incl_extends D (n+1)) (placeRestrict D n) (place_commutes D n))
  exact ((pairCoordinates (actual D n d) (D.stepSign n)).classes.symm.trans
    (relQuot D avoid n d).shapiro).trans c

def relativePoints (n : ℕ) (d : ℚ) :
    Coeff.fixedPoints ((actual D n d).induced (D.stepSign n)).act ≃+
      Coeff.fixedPoints (actual D (n+1) d).act :=
  ((pairCoordinates (actual D n d) (D.stepSign n)).points.symm.trans
    (relQuot D avoid n d).pointsEquiv).trans (relKernel D avoid n d).global.points

/-- Assemble the curve comparison from the field-only completion theorems.
The point components are independent of both completion inputs. -/
def curveComparison (absolute : RationalCompletions) (relative : RelativeCompletions) :
    Curves.Comparison D where
  sh n d _ := absoluteClasses D avoid absolute n d
  shUp n d _ := (relativeClasses D avoid relative n d).trans
    (absoluteClasses D avoid absolute (n+1) d)
  pt n d _ := absolutePoints D avoid n d
  ptUp n d _ := (relativePoints D avoid n d).trans (absolutePoints D avoid (n+1) d)

end

#print axioms absoluteClasses
#print axioms relativeClasses
#print axioms absolutePoints
#print axioms relativePoints
#print axioms intrinsicClasses
#print axioms curveComparison

end Seven.Tower.Compare
