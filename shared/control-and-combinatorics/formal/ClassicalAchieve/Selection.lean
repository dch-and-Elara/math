import Gaussian.SenderImprovement
import Gaussian.Bisector
import Posterior.Square

namespace Journal.ClassicalAchieve

open Gaussian Gaussian.Threshold Filter MeasureTheory Set
open scoped ENNReal Topology Function

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The closest centre inside the open acceptance radius, with ties broken by label. -/
def offered (c : ι → Signal d) (r : ℝ) (i : ι) : Set (Signal d) :=
  {y | dist y (c i) < r ∧ ∀ j, dist y (c i) < dist y (c j) ∨
    (dist y (c i) = dist y (c j) ∧ i ≤ j)}

theorem offered_measurable (c : ι → Signal d) (r : ℝ) (i : ι) :
    MeasurableSet (offered c r i) := by
  have hd (j : ι) : Measurable (fun y : Signal d => dist y (c j)) :=
    (continuous_id.dist continuous_const).measurable
  have hm (j : ι) : MeasurableSet {y : Signal d | dist y (c i) < dist y (c j) ∨
      (dist y (c i) = dist y (c j) ∧ i ≤ j)} := by
    by_cases h : i ≤ j
    · rw [show {y : Signal d | dist y (c i) < dist y (c j) ∨
          (dist y (c i) = dist y (c j) ∧ i ≤ j)} =
          {y | dist y (c i) < dist y (c j)} ∪ {y | dist y (c i) = dist y (c j)} by
        ext y; simp [h]]
      exact
        (measurableSet_lt (hd i) (hd j)).union (measurableSet_eq_fun (hd i) (hd j))
    · simpa only [h, and_false, or_false] using measurableSet_lt (hd i) (hd j)
  unfold offered
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_lt (hd i) measurable_const).inter (MeasurableSet.iInter hm)

omit [Fintype ι] in
theorem offered_disjoint (c : ι → Signal d) (r : ℝ) :
    Pairwise (fun i j => Disjoint (offered c r i) (offered c r j)) := by
  intro i j h
  refine Set.disjoint_left.mpr fun y hy hj => ?_
  obtain hlt | ⟨heq, hij⟩ := hy.2 j
  · exact (hj.2 i).elim (fun h' => (hlt.asymm h').elim) (fun h' => hlt.ne h'.1.symm)
  · obtain hlt | ⟨_, hji⟩ := hj.2 i
    · exact hlt.ne heq.symm
    · exact h (le_antisymm hij hji)

omit [Fintype ι] in
theorem offered_inside {c : ι → Signal d} {r : ℝ} {i : ι} {y : Signal d}
    (hy : y ∈ offered c r i) : dist y (c i) < r := hy.1

theorem offered_missed {c : ι → Signal d} {r : ℝ} {i : ι} {y : Signal d}
    (hy : y ∉ offered c r i) :
    r ≤ dist y (c i) ∨ ∃ j, j ≠ i ∧ dist y (c j) ≤ dist y (c i) := by
  classical
  by_contra! h
  apply hy
  refine ⟨h.1, fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    exact Or.inr ⟨rfl, le_rfl⟩
  · exact Or.inl (h.2 j hj)

/-- A measurable affine default with disjoint measurable replacements. -/
def patch (s : ι → Set (Signal d)) (base : Signal d → Signal d)
    (replacement : ι → Signal d → Signal d) (x : Signal d) : Signal d :=
  base x + ∑ i, (s i).indicator (fun y => replacement i y - base y) x

omit [LinearOrder ι] in
theorem patch_measurable {s : ι → Set (Signal d)} {base : Signal d → Signal d}
    {replacement : ι → Signal d → Signal d} (hs : ∀ i, MeasurableSet (s i))
    (hb : Measurable base) (hr : ∀ i, Measurable (replacement i)) :
    Measurable (patch s base replacement) :=
  hb.add (Finset.measurable_sum _ fun i _ => ((hr i).sub hb).indicator (hs i))

omit [LinearOrder ι] in
theorem patch_of_mem {s : ι → Set (Signal d)} {base : Signal d → Signal d}
    {replacement : ι → Signal d → Signal d} (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    {i : ι} {x : Signal d} (hi : x ∈ s i) :
    patch s base replacement x = replacement i x := by
  classical
  unfold patch
  rw [Finset.sum_eq_single i]
  · rw [Set.indicator_of_mem hi, add_sub_cancel]
  · intro j _ hj
    exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (hd hj) h hi) _
  · simp

omit [LinearOrder ι] in
theorem patch_of_none {s : ι → Set (Signal d)} {base : Signal d → Signal d}
    {replacement : ι → Signal d → Signal d} {x : Signal d} (hx : ∀ i, x ∉ s i) :
    patch s base replacement x = base x := by
  simp [patch, Set.indicator_of_notMem (hx _)]

def centres (e : ι → Signal d) (σ z R : ℝ) (i : ι) : Signal d := height σ R z • e i

def miss (e : ι → Signal d) (σ z r R : ℝ) (i : ι) : Set (Signal d) :=
  {n | centres e σ z R i + n ∉ offered (centres e σ z R) (r * R) i}

theorem miss_measurable (e : ι → Signal d) (σ z r R : ℝ) (i : ι) :
    MeasurableSet (miss e σ z r R i) :=
  (offered_measurable (centres e σ z R) (r * R) i).compl.preimage
    (show Measurable (fun n => centres e σ z R i + n) by fun_prop)

theorem miss_probability_limit (e : ι → Signal d) {σ r : ℝ}
    (hs : 1 / 2 < σ) (hr : 1 < r)
    (hd : Pairwise fun i j => 2 ≤ dist (signalRadius σ • e i) (signalRadius σ • e j))
    (z : ℝ) (i : ι) :
    Tendsto (fun R => R^2 * (sourceLaw d 1).real (miss e σ z r R i) / tariff R)
      atTop (𝓝 0) := by
  classical
  let S := Finset.univ.erase i
  let A (j : ι) (R : ℝ) := {n | dist (centres e σ z R i + n) (centres e σ z R j)
    ≤ dist (centres e σ z R i + n) (centres e σ z R i)}
  let B (R : ℝ) := ⋃ j ∈ S, A j R
  have hu : Tendsto (fun R => R^2 * (sourceLaw d 1).real (B R) / tariff R) atTop (𝓝 0) := by
    apply finite_miss_union (s := S) A B (Eventually.of_forall fun _ => Set.Subset.rfl)
    intro j hj
    exact skipped_pair_limit hs z (hd (Finset.mem_erase.mp hj).1.symm)
  have h := (radial_miss_limit d hr).add hu
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun R =>
    div_nonneg (mul_nonneg (sq_nonneg R) measureReal_nonneg) (Real.exp_pos _).le) ?_ h
  · filter_upwards with R
    have hsub : miss e σ z r R i ⊆ {n | r * R ≤ ‖n‖} ∪ B R := by
      intro n hn
      rcases offered_missed hn with hrad | ⟨j, hj, hn⟩
      · exact Or.inl (by simpa only [dist_eq_norm, add_sub_cancel_left, Set.mem_setOf_eq] using hrad)
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, hn⟩)
    rw [← add_div, ← mul_add]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((measureReal_mono hsub (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)) (sq_nonneg _)) (Real.exp_pos _).le


def missBound (H : ℝ) (n : Signal d) : ℝ := 18 * H^2 + 2 * ‖n‖^2

theorem missBound_integrable (H : ℝ) : Integrable (missBound (d := d) H) (sourceLaw d 1) :=
  (integrable_const _).add ((source_square_integrable d 1).const_mul _)

theorem miss_integral_limit (e : ι → Signal d) {σ r : ℝ}
    (hs : 1 / 2 < σ) (hr : 1 < r)
    (hd : Pairwise fun i j => 2 ≤ dist (signalRadius σ • e i) (signalRadius σ • e j))
    (z : ℝ) (i : ι) :
    Tendsto (fun R => (∫ n in miss e σ z r R i, missBound (height σ R z) n ∂sourceLaw d 1) /
      tariff R) atTop (𝓝 0) := by
  have h := miss_probability_limit e hs hr hd z i
  have hsum := ((((plateau_height_limit σ z).pow 2).const_mul 18).mul h).add
    ((negligible_noise_moment _ h).const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  unfold missBound
  rw [integral_add (integrable_const _) ((source_square_integrable d 1).restrict.const_mul _),
    setIntegral_const, smul_eq_mul, integral_const_mul]
  have ht : 0 < tariff R := Real.exp_pos _
  field_simp

end

end Journal.ClassicalAchieve
