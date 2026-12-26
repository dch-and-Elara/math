import Gaussian.RareRate
import Gaussian.SourceMoment

namespace Journal.Gaussian
open Threshold MeasureTheory Filter Set
open scoped Topology Function

variable {d : ℕ} {σ : ℝ} {ι : Type} [Fintype ι] [LinearOrder ι]

def discarded (e : ι → Signal d) (σ : ℝ) (m : ι → ℝ) (R : ℝ) (i : ι) :=
  ⋃ j ∈ Finset.univ.filter (· < i), trigger (e i) σ (m i) R ∩ trigger (e j) σ (m j) R

def assigned (e : ι → Signal d) (σ : ℝ) (m : ι → ℝ) (R : ℝ) (i : ι) :=
  trigger (e i) σ (m i) R \ discarded e σ m R i

variable (e : ι → Signal d) (m : ι → ℝ)

theorem discarded_subset (σ R : ℝ) (i : ι) :
    discarded e σ m R i ⊆ trigger (e i) σ (m i) R :=
  iUnion₂_subset fun _ _ => inter_subset_left

theorem discarded_measurable (σ R : ℝ) (i : ι) : MeasurableSet (discarded e σ m R i) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ =>
    (measurableSet_trigger ..).inter (measurableSet_trigger ..)

theorem assigned_measurable (σ R : ℝ) (i : ι) : MeasurableSet (assigned e σ m R i) :=
  (measurableSet_trigger ..).diff (discarded_measurable e m σ R i)

theorem assigned_disjoint (σ R : ℝ) : Pairwise (Disjoint on assigned e σ m R) := by
  have hd {i j : ι} (hij : i < j) : Disjoint (assigned e σ m R i) (assigned e σ m R j) := by
    rw [Set.disjoint_left]
    exact fun _ hx hy => hy.2 <| mem_iUnion₂.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,hy.1,hx.1⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hd h
  · exact (hd h).symm

theorem discarded_scaled_zero (hs : 1 / 2 < σ) (he : ∀ i, ‖e i‖ = 1)
    (hi : Function.Injective e) (i : ι) :
    Tendsto (fun R => R ^ 2 * ((sourceLaw d σ).real (discarded e σ m R i) / sourceMass σ R))
      atTop (𝓝 0) := by
  let s := Finset.univ.filter (fun j => j < i)
  let A := fun (R : ℝ) (j : ι) => trigger (e i) σ (m i) R ∩ trigger (e j) σ (m j) R
  let F := fun (R : ℝ) (j : ι) => R^2 * ((sourceLaw d σ).real (A R j) / sourceMass σ R)
  have hz (j : ι) (hj : j ∈ s) : Tendsto (fun R => F R j) atTop (𝓝 0) := by
    obtain ⟨δ,hδ,H⟩ := trigger_overlap_decay hs (he i) (he j)
      (hi.ne (Finset.mem_filter.mp hj).2.ne') (m i) (m j)
    refine squeeze_zero' ?_ ?_ (sq_exp_zero hδ)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact mul_nonneg (sq_nonneg _) (div_nonneg measureReal_nonneg (sourceMass_pos σ hR).le)
    · filter_upwards [H] with R hR
      exact mul_le_mul_of_nonneg_left hR (sq_nonneg _)
  have hsum : Tendsto (fun R => ∑ j ∈ s, F R j) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum s hz)
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact mul_nonneg (sq_nonneg _) (div_nonneg measureReal_nonneg (sourceMass_pos σ hR).le)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    unfold F
    rw [← Finset.mul_sum, ← Finset.sum_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (measureReal_biUnion_finset_le s (A R)) (sourceMass_pos σ hR).le) (sq_nonneg _)

theorem discarded_mass_zero (hs : 1 / 2 < σ) (he : ∀ i, ‖e i‖ = 1)
    (hi : Function.Injective e) (i : ι) :
    Tendsto (fun R => (sourceLaw d σ).real (discarded e σ m R i) / sourceMass σ R)
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (discarded_scaled_zero e m hs he hi i)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact div_nonneg measureReal_nonneg (sourceMass_pos σ hR).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    exact le_mul_of_one_le_left (div_nonneg measureReal_nonneg
      (sourceMass_pos σ (by linarith : 0 < R)).le) (by nlinarith)

theorem assigned_mass_limit (hs : 1/2 < σ) (he : ∀ i, ‖e i‖ = 1)
    (hi : Function.Injective e) (i : ι) (hm : 0 < m i) :
    Tendsto (fun R => (sourceLaw d σ).real (assigned e σ m R i) / sourceMass σ R)
      atTop (𝓝 (m i)) := by
  have h := (trigger_mass_limit hs hm (he i)).sub (discarded_mass_zero e m hs he hi i)
  rw [sub_zero] at h
  apply h.congr
  intro R
  rw [assigned, measureReal_sdiff (discarded_subset e m σ R i)
    (discarded_measurable e m σ R i) (measure_ne_top _ _), sub_div]

#print axioms assigned_mass_limit
end Journal.Gaussian

