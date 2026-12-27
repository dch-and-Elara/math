import Affine.PrimePeriods
import Affine.ProductBoundary

open Finset Matrix

namespace Affine.FiniteAlphabet

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype K] [Field K]
set_option linter.unusedSectionVars false

@[simp] theorem singletonReveal_val (i : ι) : (singletonReveal i).val = {i} := rfl

@[simp] theorem singletonReveal_slot (i : ι) (j : Fin 1) : slot (singletonReveal i) j = i := by
  have h := slot_mem (singletonReveal i) j
  simpa using h

@[simp] theorem singleton_minor_det (A : Matrix ι ι K) (i j : ι) :
    (minor A (singletonReveal i) (singletonReveal j)).det = A i j := by
  rw [Matrix.det_fin_one]
  simp [minor]

noncomputable def observedMarginal (g : (ι → K) → ℝ) (i : ι) (a : K) : ℝ :=
  profileAt (pivotSplit (singletonReveal i)) g (fun _ => a)

@[instance_reducible] noncomputable def observedOrder (g : (ι → K) → ℝ) (i : ι) : LinearOrder K :=
  priorityOrder (observedMarginal g i)

private theorem matched_row_align_value (A : Matrix ι ι K) (b : ι → K)
    (hA : IsUnit A.det) (ord : ι → LinearOrder K) (f g : (ι → K) → ℝ)
    (hfg : f = g ∘ affineMap A b) (hf : OrderedCoordinates ord f)
    (he : firstLevel g = firstLevel f)
    (e : Equiv.Perm ι) (he' : ∀ i, A i (e i) ≠ 0) (i : ι)
    (x y : ι → K) (hrest : ∀ j, j ≠ e i → x j = y j)
    (hobs : observedMarginal g i (affineMap A b x i) ≤ observedMarginal g i (affineMap A b y i)) :
    f x ≤ f y := by
  subst f
  let S := singletonReveal i
  let J := singletonReveal (e i)
  let E := singletonReveal.symm.trans (e.trans singletonReveal)
  have hunit (T : Reveal ι 1) : IsUnit (minor A T (E T)).det := by
    obtain ⟨t,rfl⟩ := singletonReveal.surjective T
    simpa only [E, Equiv.trans_apply, Equiv.symm_apply_apply, singleton_minor_det] using
      isUnit_iff_ne_zero.mpr (he' t)
  have hE : E S = J := by simp [E,S,J]
  have hEq := singleton_pivots_saturate A b hA ord g hf he E hunit S
  rw [hE] at hEq
  have hp : IsUnit (minor A S J).det := by
    simpa only [S,J,singleton_minor_det] using isUnit_iff_ne_zero.mpr (he' i)
  let w := (pivotSplit J x).2
  have hw : (pivotSplit J y).2 = w := by
    funext j
    have hj : (j : ι) ≠ e i := by simpa [J] using j.property
    exact (hrest j hj).symm
  let d := shiftFor A b S J w
  let ux := (pivotSplit J x).1 - d
  let uy := (pivotSplit J y).1 - d
  have hrow (z : ι → K) (hz : (pivotSplit J z).2 = w) :
      affineBijection (minor A S J) 0 hp ((pivotSplit J z).1 - d) =
        (pivotSplit S (affineMap A b z)).1 := by
    have H := pivot_affine_row A b S J (pivotSplit J z).1 w
    rw [← hz, Equiv.symm_apply_apply] at H
    rw [hz] at H
    change affineMap (minor A S J) 0 ((pivotSplit J z).1 - d) = _
    rw [H]
    unfold affineMap d shiftFor
    rw [add_zero,mulVec_sub,matrix_inverse_cancel _ hp,sub_neg_eq_add]
    rfl
  have hr (z : ι → K) :
      (pivotSplit S (affineMap A b z)).1 = fun _ => affineMap A b z i := by
    funext j
    rw [pivotSplit_fst, show slot S j = i from singletonReveal_slot i j]
  have hob : profileAt (pivotSplit S) g (affineBijection (minor A S J) 0 hp ux) ≤
      profileAt (pivotSplit S) g (affineBijection (minor A S J) 0 hp uy) := by
    dsimp only [ux,uy]
    rw [hrow x rfl, hrow y hw, hr x, hr y]
    exact hobs
  have h := singleton_pivot_alignment A b hA ord g hf S J hp hEq hob w
  change fibers J (g ∘ affineMap A b) (ux + d) w ≤
    fibers J (g ∘ affineMap A b) (uy + d) w at h
  have hx' : (pivotSplit J).symm ((pivotSplit J x).1,w) = x :=
    (pivotSplit J).symm_apply_apply x
  have hy' : (pivotSplit J).symm ((pivotSplit J y).1,w) = y := by
    rw [← hw]
    exact (pivotSplit J).symm_apply_apply y
  simpa only [ux,uy,sub_add_cancel,fibers,hx',hy'] using h

/-- A common observed alphabet order aligns every saturated pivot and every exterior assignment. -/
theorem matched_row_alignment (A : Matrix ι ι K) (b : ι → K)
    (hA : IsUnit A.det) (ord : ι → LinearOrder K) (f g : (ι → K) → ℝ)
    (hfg : f = g ∘ affineMap A b) (hf : OrderedCoordinates ord f)
    (he : firstLevel g = firstLevel f)
    (e : Equiv.Perm ι) (he' : ∀ i, A i (e i) ≠ 0) (i : ι)
    (x y : ι → K) (hrest : ∀ j, j ≠ e i → x j = y j)
    (hobs : @LE.le _ (observedOrder g i).toLE (affineMap A b x i) (affineMap A b y i)) :
    f x ≤ f y :=
  matched_row_align_value A b hA ord f g hfg hf he e he' i x y hrest (priority_mono _ hobs)

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.matched_row_alignment
