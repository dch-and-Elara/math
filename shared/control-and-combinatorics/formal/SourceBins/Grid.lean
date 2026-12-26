import Gaussian.GaussianModel
import Mathlib.Algebra.Order.Floor.Semiring

namespace Journal.SourceBins

open Journal.Gaussian MeasureTheory Set
open scoped InnerProductSpace Function

variable {d : ℕ}

noncomputable def projection (e x : Signal d) : ℝ := ⟪e, x⟫_ℝ

@[fun_prop] theorem measurable_projection (e : Signal d) : Measurable (projection e) := by
  unfold projection
  fun_prop

noncomputable def projectionBand (e : Signal d) (L : ℝ) : Set (Signal d) :=
  projection e ⁻¹' Icc (-L) L

theorem measurableSet_projectionBand (e : Signal d) (L : ℝ) : MeasurableSet (projectionBand e L) :=
  (measurable_projection e) measurableSet_Icc

theorem mem_projectionBand_iff {e x : Signal d} {L : ℝ} :
    x ∈ projectionBand e L ↔ |projection e x| ≤ L := abs_le.symm

/-- One extra box includes the upper endpoint even when `2 * L / w`
is an integer. Clipping that box to the band may leave a singleton. -/
noncomputable def binCount (L w : ℝ) : ℕ := ⌊2 * L / w⌋₊ + 1

abbrev BinIndex (L w : ℝ) := Fin (binCount L w)

noncomputable def leftEndpoint (L w : ℝ) (i : BinIndex L w) : ℝ := -L + (i.val : ℝ) * w

noncomputable def binInterval (L w : ℝ) (i : BinIndex L w) : Set ℝ :=
  Icc (-L) L ∩ Ico (leftEndpoint L w i) (leftEndpoint L w i + w)

/-- The complete source event used as the source argument of `conditionalBinState`. -/
noncomputable def sourceBin (e : Signal d) (L w : ℝ) (i : BinIndex L w) : Set (Signal d) :=
  projection e ⁻¹' binInterval L w i

theorem measurableSet_sourceBin (e : Signal d) (L w : ℝ) (i : BinIndex L w) :
    MeasurableSet (sourceBin e L w i) :=
  (measurable_projection e) (measurableSet_Icc.inter measurableSet_Ico)

theorem binCount_le (L w : ℝ) (hL : 0 ≤ L) (hw : 0 < w) :
    (binCount L w : ℝ) ≤ 2 * L / w + 1 := by
  unfold binCount
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

theorem sourceBin_subset_band (e : Signal d) (L w : ℝ) (i : BinIndex L w) :
    sourceBin e L w i ⊆ projectionBand e L := fun _ hx => hx.1

theorem sourceBin_projection_bounds {e x : Signal d} {L w : ℝ} {i : BinIndex L w}
    (hx : x ∈ sourceBin e L w i) :
    leftEndpoint L w i ≤ projection e x ∧ projection e x < leftEndpoint L w i + w := hx.2

theorem sourceBin_projection_sub_left {e x : Signal d} {L w : ℝ} {i : BinIndex L w}
    (hx : x ∈ sourceBin e L w i) : 0 ≤ projection e x - leftEndpoint L w i ∧
      projection e x - leftEndpoint L w i < w := by
  obtain ⟨hl, hu⟩ := sourceBin_projection_bounds hx
  exact ⟨by linarith, by linarith⟩

theorem sourceBin_projection_diff {e x y : Signal d} {L w : ℝ} {i : BinIndex L w}
    (hx : x ∈ sourceBin e L w i) (hy : y ∈ sourceBin e L w i) :
    |projection e x - projection e y| ≤ w := by
  obtain ⟨hxl,hxu⟩ := sourceBin_projection_bounds hx
  obtain ⟨hyl,hyu⟩ := sourceBin_projection_bounds hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sourceBin_pairwiseDisjoint (e : Signal d) (L : ℝ) {w : ℝ} (hw : 0 < w) :
    Pairwise (Disjoint on (sourceBin e L w)) := by
  have hsep {i j : BinIndex L w} (hij : i < j) : Disjoint (sourceBin e L w i) (sourceBin e L w j) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have h₀ : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
    have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h₀
    have h := mul_le_mul_of_nonneg_right hij' hw.le
    have hxi := (sourceBin_projection_bounds hx).2
    have hxj := (sourceBin_projection_bounds hy).1
    unfold leftEndpoint at hxi hxj
    linarith only [h,hxi,hxj]
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact hsep hij
  · exact (hsep hji).symm

theorem iUnion_sourceBin (e : Signal d) (L : ℝ) {w : ℝ} (hw : 0 < w) :
    (⋃ i : BinIndex L w, sourceBin e L w i) = projectionBand e L := by
  apply Subset.antisymm
  · exact iUnion_subset (sourceBin_subset_band e L w)
  · intro x hx
    let u := projection e x
    let k := ⌊(u + L) / w⌋₊
    have hx' : u ∈ Icc (-L) L := hx
    have hn : 0 ≤ (u + L) / w := div_nonneg (by linarith [hx'.1]) hw.le
    have hk : k < binCount L w := by
      apply Nat.lt_succ_of_le
      exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hx'.2]) hw.le)
    let i : BinIndex L w := ⟨k,hk⟩
    have hlo : (k : ℝ) * w ≤ u + L := (le_div_iff₀ hw).mp (Nat.floor_le hn)
    have hhi : u + L < ((k : ℝ) + 1) * w := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
    refine mem_iUnion.mpr ⟨i,hx',?_⟩
    change -L + (k : ℝ) * w ≤ u ∧ u < -L + (k : ℝ) * w + w
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

#print axioms measurableSet_sourceBin
#print axioms sourceBin_pairwiseDisjoint
#print axioms sourceBin_projection_diff
#print axioms iUnion_sourceBin

end Journal.SourceBins
