import SignalGrid.Shift
import Gaussian.GaussianModel
import Mathlib.Data.Int.Interval

namespace Journal.SignalGrid

open Journal.Gaussian (Signal)
open MeasureTheory Set
open scoped BigOperators Function

noncomputable section

/-- Integer coordinates whose translated unit intervals can meet the normalized
support cube. The translation in every coordinate lies in [0, 1]. -/
def axisIndices (L r : ℝ) : Finset ℤ :=
  Finset.Icc ⌊-(L / r) - 1⌋ ⌊L / r⌋

abbrev GridIndex (d : ℕ) (L r : ℝ) := Fin d → ↑(axisIndices L r)

/-- The box with untrimmed left coordinate r * (a i + k i) + s has an
s-wide margin at both faces. We use half-open intervals to assign endpoints
unambiguously at s = 0. The box is intersected with the support ball. -/
def gridCell {d : ℕ} (a : Fin d → ℝ) (L r s : ℝ) (k : GridIndex d L r) : Set (Signal d) :=
  {x | ‖x‖ ≤ L ∧ ∀ i,
    x i / r ∈ Ico (a i + ((k i : ℤ) : ℝ) + 2 * s / r) (a i + ((k i : ℤ) : ℝ) + 1)}

theorem gridCell_measurable {d : ℕ} (a : Fin d → ℝ) (L r s : ℝ) (k : GridIndex d L r) :
    MeasurableSet (gridCell a L r s k) := by
  have hb : MeasurableSet {x : Signal d | ‖x‖ ≤ L} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hcoord (i : Fin d) : Measurable (fun x : Signal d => x i / r) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.div_const r
  let A (i : Fin d) : Set (Signal d) := (fun x => x i / r) ⁻¹'
    Ico (a i + ((k i : ℤ) : ℝ) + 2 * s / r) (a i + ((k i : ℤ) : ℝ) + 1)
  have heq : gridCell a L r s k = {x | ‖x‖ ≤ L} ∩ ⋂ i, A i := by
    ext x
    simp [gridCell, A]
  rw [heq]
  exact hb.inter (MeasurableSet.iInter fun i => measurableSet_Ico.preimage (hcoord i))

theorem gridCell_dist_le {d : ℕ} (a : Fin d → ℝ) {L r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (k : GridIndex d L r) {x y : Signal d} (hx : x ∈ gridCell a L r s k)
    (hy : y ∈ gridCell a L r s k) :
    dist x y ≤ Real.sqrt d * r := by
  have hs' : 0 ≤ 2 * s / r := div_nonneg (mul_nonneg (by norm_num) hs) hr.le
  have hcoord (i : Fin d) : dist (x i) (y i) ≤ r := by
    have hxi := hx.2 i
    have hyi := hy.2 i
    have hsub : x i / r - y i / r ≤ 1 := by linarith [hxi.2, hyi.1]
    have hsub' : y i / r - x i / r ≤ 1 := by linarith [hyi.2, hxi.1]
    rw [← sub_div] at hsub hsub'
    rw [Real.dist_eq, abs_le]
    have hxy := (div_le_iff₀ hr).1 hsub
    have hyx := (div_le_iff₀ hr).1 hsub'
    exact ⟨by linarith, by linarith⟩
  calc
    dist x y = Real.sqrt (∑ i, dist (x i) (y i) ^ 2) := EuclideanSpace.dist_eq x y
    _ ≤ Real.sqrt (∑ _i : Fin d, r ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hcoord i) 2)
    _ = Real.sqrt d * r := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr.le]

private theorem separated_of_lt {d : ℕ} (a : Fin d → ℝ) {L r s : ℝ} (hr : 0 < r)
    {k l : GridIndex d L r} {i : Fin d} (hkl : (k i : ℤ) < (l i : ℤ))
    {x y : Signal d} (hx : x ∈ gridCell a L r s k) (hy : y ∈ gridCell a L r s l) :
    2 * s < dist x y := by
  have hcast : ((k i : ℤ) : ℝ) + 1 ≤ ((l i : ℤ) : ℝ) := by
    exact_mod_cast (Int.add_one_le_iff.mpr hkl)
  have hxi := hx.2 i
  have hyi := hy.2 i
  have hsub : 2 * s / r < y i / r - x i / r := by linarith [hxi.2, hyi.1]
  rw [← sub_div] at hsub
  have hd : 2 * s < y i - x i := (div_lt_div_iff_of_pos_right hr).1 hsub
  have hcoord : |y i - x i| ≤ dist x y := by
    simpa only [Real.dist_eq, dist_comm y x] using PiLp.dist_apply_le y x i
  exact hd.trans_le ((le_abs_self _).trans hcoord)

theorem gridCell_separated {d : ℕ} (a : Fin d → ℝ) {L r s : ℝ} (hr : 0 < r)
    {k l : GridIndex d L r} (hkl : k ≠ l) {x y : Signal d}
    (hx : x ∈ gridCell a L r s k) (hy : y ∈ gridCell a L r s l) :
    2 * s < dist x y := by
  have hcoord : ∃ i, (k i : ℤ) ≠ (l i : ℤ) := by
    by_contra! h
    exact hkl (funext fun i => Subtype.ext (h i))
  obtain ⟨i, hi⟩ := hcoord
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact separated_of_lt a hr hi hx hy
  · rw [dist_comm]
    exact separated_of_lt a hr hi hy hx

theorem gridCell_pairwiseDisjoint {d : ℕ} (a : Fin d → ℝ) {L r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) :
    Pairwise (Disjoint on gridCell a L r s) := by
  intro k l hkl
  refine Set.disjoint_left.2 fun x hx hy => ?_
  have h := gridCell_separated a hr hkl hx hy
  rw [dist_self] at h
  linarith

theorem gridIndex_card_le (d : ℕ) {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) :
    (Fintype.card (GridIndex d L r) : ℝ) ≤ (3 : ℝ) ^ d * (1 + L / r) ^ d := by
  have hnonneg : 0 ≤ L / r := div_nonneg hL hr.le
  have hlohi : ⌊-(L / r) - 1⌋ ≤ ⌊L / r⌋ :=
    Int.floor_mono (by linarith)
  have hcountZ : ((axisIndices L r).card : ℤ) = ⌊L / r⌋ + 1 - ⌊-(L / r) - 1⌋ :=
    Int.card_Icc_of_le _ _ (by omega)
  have hcount : ((axisIndices L r).card : ℝ) =
      (⌊L / r⌋ : ℤ) + 1 - ((⌊-(L / r) - 1⌋ : ℤ) : ℝ) := by
    exact_mod_cast hcountZ
  have haxis : (Fintype.card (↑(axisIndices L r)) : ℝ) ≤ 3 * (1 + L / r) := by
    rw [Fintype.card_coe, hcount]
    linarith [Int.floor_le (L / r), Int.lt_floor_add_one (-(L / r) - 1)]
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) haxis d

private theorem exists_cell_of_outside_gaps {d : ℕ} (a : Fin d → ℝ)
    {L r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (ha : ∀ i, 0 ≤ a i ∧ a i + 2 * s / r ≤ 1)
    {x : Signal d} (hx : ‖x‖ ≤ L)
    (hg : ∀ i, x ∉ gap (fun x : Signal d => x i / r) (a i) (2 * s / r)) :
    ∃ k : GridIndex d L r, x ∈ gridCell a L r s k := by
  have hs' : 0 ≤ 2 * s / r := div_nonneg (mul_nonneg (by norm_num) hs) hr.le
  have hin (i : Fin d) : ⌊x i / r - a i⌋ ∈ axisIndices L r := by
    have hnorm : |x i| ≤ L := by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx
    obtain ⟨hlo, hhi⟩ := abs_le.1 hnorm
    have h₀ : -(L / r) ≤ x i / r := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hlo hr.le
    have h₁ : x i / r ≤ L / r := div_le_div_of_nonneg_right hhi hr.le
    exact Finset.mem_Icc.2 ⟨Int.floor_mono (by linarith [(ha i).2]),
      Int.floor_mono (by linarith [(ha i).1])⟩
  let k : GridIndex d L r := fun i => ⟨⌊x i / r - a i⌋, hin i⟩
  refine ⟨k, hx, ?_⟩
  intro i
  exact mem_retained_interval (u := x i / r) (ha i).1 (ha i).2 (hg i)

/-- A dimension-only constant for the diameter, lost mass, and number of boxes. -/
def gridConstant (d : ℕ) : ℝ :=
  max (Real.sqrt d) (max (4 * (d : ℝ)) ((3 : ℝ) ^ d))

/-- A bounded signal law admits a shifted, trimmed grid of nonempty measurable
cells. Each of the dimension-dependent bounds uses the same gridConstant. -/
theorem exists_separated_grid {d : ℕ} (μ : Measure (Signal d)) [IsFiniteMeasure μ]
    {L r s : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ r / 4)
    (hsupp : μ {x | L < ‖x‖} = 0) :
    ∃ (a : Fin d → ℝ) (F : Finset (GridIndex d L r)),
      (∀ i, 0 ≤ a i ∧ a i + 2 * s / r ≤ 1) ∧
      (∀ k ∈ F, (gridCell a L r s k).Nonempty ∧ MeasurableSet (gridCell a L r s k)) ∧
      Pairwise (Disjoint on gridCell a L r s) ∧
      (∀ k, ∀ x ∈ gridCell a L r s k, ∀ y ∈ gridCell a L r s k,
        dist x y ≤ gridConstant d * r) ∧
      (∀ k l, k ≠ l → ∀ x ∈ gridCell a L r s k, ∀ y ∈ gridCell a L r s l,
        s ≤ dist x y) ∧
      μ.real (⋃ k ∈ F, gridCell a L r s k)ᶜ ≤ gridConstant d * (s / r) * μ.real univ ∧
      (F.card : ℝ) ≤ gridConstant d * (1 + L / r) ^ d := by
  classical
  let δ := 2 * s / r
  have hδ : 0 ≤ δ := div_nonneg (mul_nonneg (by norm_num) hs) hr.le
  have hδ' : δ ≤ 1 / 2 := by
    apply (div_le_iff₀ hr).2
    linarith
  let f (i : Fin d) (x : Signal d) := x i / r
  have hf (i : Fin d) : Measurable (f i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.div_const r
  choose a ha h₁ hmass using (fun i => exists_small_gap μ (hf i) hδ hδ')
  let F := Finset.univ.filter (fun k : GridIndex d L r => (gridCell a L r s k).Nonempty)
  have ha' (i : Fin d) : 0 ≤ a i ∧ a i + δ ≤ 1 := ⟨ha i, h₁ i⟩
  refine ⟨a, F, ha', ?_, gridCell_pairwiseDisjoint a hr hs, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact ⟨(Finset.mem_filter.1 hk).2, gridCell_measurable a L r s k⟩
  · intro k x hx y hy
    exact (gridCell_dist_le a hr hs k hx hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)
  · intro k l hkl x hx y hy
    exact (show s ≤ 2 * s by linarith).trans (gridCell_separated a hr hkl hx hy).le
  · let B := ⋃ i, gap (f i) (a i) δ
    let T : Set (Signal d) := {x | L < ‖x‖}
    have hinc : (⋃ k ∈ F, gridCell a L r s k)ᶜ ⊆ B ∪ T := by
      intro x hx
      by_contra h
      have hxL : ‖x‖ ≤ L := le_of_not_gt (fun hxT => h (Or.inr hxT))
      have hxB : ∀ i, x ∉ gap (f i) (a i) δ :=
        fun i hi => h (Or.inl (mem_iUnion.2 ⟨i, hi⟩))
      obtain ⟨k, hk⟩ := exists_cell_of_outside_gaps a hr hs ha' hxL hxB
      have hkF : k ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x, hk⟩⟩
      exact hx (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hkF, hk⟩⟩)
    have hT : μ.real T = 0 := by simp [Measure.real, T, hsupp]
    calc
      _ ≤ μ.real (B ∪ T) := measureReal_mono hinc
      _ ≤ μ.real B := by simpa only [hT, add_zero] using measureReal_union_le (μ := μ) B T
      _ ≤ ∑ i, μ.real (gap (f i) (a i) δ) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin d, 2 * δ * μ.real univ := Finset.sum_le_sum fun i _ => hmass i
      _ = (4 * (d : ℝ)) * (s / r) * μ.real univ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (div_nonneg hs hr.le)) measureReal_nonneg
  · have hF : F.card ≤ Fintype.card (GridIndex d L r) := Finset.card_le_univ F
    exact (Nat.cast_le.mpr hF).trans ((gridIndex_card_le d hL hr).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (pow_nonneg (by positivity) _)))

#print axioms gridCell_measurable
#print axioms gridCell_dist_le
#print axioms gridCell_separated
#print axioms gridIndex_card_le
#print axioms exists_separated_grid

end
end Journal.SignalGrid
