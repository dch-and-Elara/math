import Width.Arithmetic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Matrix BigOperators Topology

namespace Width

variable {I : Type*} [Fintype I]

/-- A bounded nonnegative orbit whose coordinate sum stays away from zero
    yields a nonzero fixed vector by Cesàro averaging. -/
theorem fixed_vector_of_bounded_orbit (P : Matrix I I ℝ) (x : ℕ → I → ℝ)
    (M a : ℝ) (ha : 0 < a) (hx : ∀ n, P *ᵥ x n = x (n+1))
    (hbound : ∀ n i, 0 ≤ x n i ∧ x n i ≤ M) (hmass : ∀ n, a ≤ ∑ i, x n i) :
    ∃ y : I → ℝ, y ≠ 0 ∧ P *ᵥ y = y := by
  let K : Set (I → ℝ) := Set.Icc (fun _ => 0) (fun _ => M) ∩ {y | a ≤ ∑ i, y i}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_finsetSum _ (fun i _ => continuous_apply i)))
  let avg : ℕ → I → ℝ := fun n i => (n+1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), x j i
  have hpos (n : ℕ) : 0 < (n+1 : ℝ) := by positivity
  have havg (n : ℕ) : avg n ∈ K := by
    refine ⟨⟨fun i => ?_, fun i => ?_⟩,?_⟩
    · exact mul_nonneg (inv_nonneg.mpr (hpos n).le)
        (Finset.sum_nonneg (fun j _ => (hbound j i).1))
    · change (n+1 : ℝ)⁻¹ * (∑ j ∈ Finset.range (n+1), x j i) ≤ M
      rw [← div_eq_inv_mul, div_le_iff₀ (hpos n)]
      simpa [mul_comm] using (Finset.sum_le_sum (s := Finset.range (n+1))
        (f := fun j => x j i) (g := fun _ => M) (fun j _ => (hbound j i).2))
    · change a ≤ ∑ i, (n+1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), x j i
      rw [← Finset.mul_sum, Finset.sum_comm, ← div_eq_inv_mul, le_div_iff₀ (hpos n)]
      simpa [mul_comm] using (Finset.sum_le_sum (s := Finset.range (n+1))
        (f := fun _ => a) (g := fun j => ∑ i, x j i) (fun j _ => hmass j))
  obtain ⟨y,hy,hyc⟩ := hK.exists_mapClusterPt (u := avg) (f := atTop)
    (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall havg)))
  obtain ⟨U,hUF,hu⟩ := mapClusterPt_iff_ultrafilter.mp hyc
  have hcon : Continuous (fun v : I → ℝ => P *ᵥ v) := by
    apply continuous_pi
    intro i
    change Continuous (fun v : I → ℝ => ∑ j, P i j * v j)
    exact continuous_finsetSum Finset.univ (fun j _ => continuous_const.mul (continuous_apply j))
  have hdiff (n : ℕ) (i : I) :
      (P *ᵥ avg n) i - avg n i = (n+1 : ℝ)⁻¹ * (x (n+1) i - x 0 i) := by
    have hmul : (P *ᵥ avg n) i = (n+1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), x (j+1) i := by
      have he : avg n = ((n+1 : ℝ)⁻¹) • (∑ j ∈ Finset.range (n+1), x j) := by
        funext k
        simp [avg, Finset.sum_apply, smul_eq_mul]
      change P.mulVecLin (avg n) i = _
      rw [he, map_smul, map_sum]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => congrFun (hx j) i)
    have hs :
        (∑ j ∈ Finset.range (n+1), x (j+1) i) - (∑ j ∈ Finset.range (n+1), x j i) =
        x (n+1) i - x 0 i := by
      have hh :
          (∑ j ∈ Finset.range (n+1), x (j+1) i) + x 0 i =
            (∑ j ∈ Finset.range (n+1), x j i) + x (n+1) i := by
        exact (Finset.sum_range_succ' (fun j => x j i) (n+1)).symm.trans (Finset.sum_range_succ _ _)
      linarith
    rw [hmul]
    change _ - (n+1 : ℝ)⁻¹ * _ = _
    rw [← mul_sub, hs]
  have hzero (i : I) :
      Tendsto (fun n => (P *ᵥ avg n) i - avg n i) atTop (𝓝 0) := by
    refine squeeze_zero_norm (f := fun n : ℕ => (P *ᵥ avg n) i - avg n i) (a := fun n => (n+1 : ℝ)⁻¹ * M) ?_ ?_
    · intro n
      rw [hdiff, norm_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hpos n).le)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hpos n).le)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hbound (n+1) i).1,(hbound (n+1) i).2,(hbound 0 i).1,(hbound 0 i).2]
    · have hlim : Tendsto (fun n : ℕ => (n+1 : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp hlim).mul_const M
  have hfix : P *ᵥ y = y := by
    funext i
    have hdiff' : Tendsto (fun n => (P *ᵥ avg n) i - avg n i) (U : Filter ℕ)
        (𝓝 ((P *ᵥ y) i - y i)) :=
      (((continuous_apply i).comp hcon).continuousAt.tendsto.comp hu).sub
        ((continuous_apply i).continuousAt.tendsto.comp hu)
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff' ((hzero i).mono_left hUF))
  refine ⟨y, ?_, hfix⟩
  intro he
  have h : a ≤ ∑ i, y i := hy.2
  rw [he] at h
  simp at h
  exact ha.not_ge h

end Width



