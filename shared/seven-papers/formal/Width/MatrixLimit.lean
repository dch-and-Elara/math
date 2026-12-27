import Width.ShiftLimit
import Mathlib.Tactic.Linarith

open Set Filter MeasureTheory
open scoped Matrix BigOperators Topology BoundedContinuousFunction

namespace Width

variable {L X I : Type*} [TopologicalSpace L] [DiscreteTopology L]
    [TopologicalSpace X] [Fintype I]

/-- A clipped residual is bounded and continuous on the discrete-label
    product, with exactly the same zero set as the matrix recurrence. -/
noncomputable def recurrenceResidual (B : L → Matrix I I ℝ) (v : X → I → ℝ)
    (hv : Continuous v) : (ℤ → L × X) →ᵇ ℝ := by
  let g : (ℤ → L × X) → ℝ := fun p => min 1 (∑ i, |(B (p 0).1 *ᵥ v (p 0).2) i - v (p 1).2 i|)
  have hc (n : ℤ) (i : I) : Continuous (fun p : ℤ → L × X => v (p n).2 i) :=
    (continuous_apply i).comp (hv.comp (continuous_snd.comp (continuous_apply n)))
  have hb (i j : I) : Continuous (fun p : ℤ → L × X => B (p 0).1 i j) :=
    (continuous_of_discreteTopology (f := fun l => B l i j)).comp
      (continuous_fst.comp (continuous_apply 0))
  have hg : Continuous g := by
    apply continuous_const.min
    apply continuous_finsetSum
    intro i _
    apply Continuous.abs
    apply Continuous.sub _ (hc 1 i)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ (fun j _ => (hb i j).mul (hc 0 j))
  have hnon (p : ℤ → L × X) : 0 ≤ g p :=
    le_min zero_le_one (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  exact BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ 1 (by
    intro p q
    have hp : g p ≤ 1 := min_le_left _ _
    have hq : g q ≤ 1 := min_le_left _ _
    rw [Real.dist_eq, abs_le]
    change -(1 : ℝ) ≤ g p - g q ∧ g p - g q ≤ 1
    constructor <;> linarith [hnon p, hnon q])

theorem recurrenceResidual_eq_zero (B : L → Matrix I I ℝ) (v : X → I → ℝ)
    (hv : Continuous v) (p : ℤ → L × X) :
    recurrenceResidual B v hv p = 0 ↔ B (p 0).1 *ᵥ v (p 0).2 = v (p 1).2 := by
  change min 1 (∑ i, |(B (p 0).1 *ᵥ v (p 0).2) i - v (p 1).2 i|) = 0 ↔ _
  rw [min_eq_iff]
  simp only [one_ne_zero, false_and, false_or]
  constructor
  · rintro ⟨he,_⟩
    funext i
    have hi := Finset.single_le_sum (f := fun i => |(B (p 0).1 *ᵥ v (p 0).2) i - v (p 1).2 i|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    rw [he] at hi
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)))
  · intro he
    simp [he]

/-- The mean multiplicative loss controls the clipped recurrence residual,
    and hence supplies a stationary law on exact matrix trajectories. -/
theorem normalized_blocks_stationary [T2Space X] [CompactSpace X]
    [MeasurableSpace (ℤ → L × X)] [BorelSpace (ℤ → L × X)]
    [HasOuterApproxClosed (ℤ → L × X)] {N : Type*} (F : Filter N) [NeBot F]
    (len : L → ℕ) (hfinite : ∀ m, Set.Finite {l : L | len l ≤ m})
    (B : L → Matrix I I ℝ) (v : X → I → ℝ) (hv : Continuous v)
    (k : N → ℕ) (hk : ∀ i, 0 < k i) (hkInf : Tendsto k F atTop)
    (p : N → ℤ → L × X) (fill bound : ℕ)
    (hfill : ∀ i j, ¬ (0 ≤ j ∧ j < (k i : ℤ)) → len (p i j).1 ≤ fill)
    (hmean : ∀ i, ∑ j ∈ Finset.range (k i), len (p i (j : ℤ)).1 ≤ bound * k i)
    (b : N → ℕ → ℝ) (hb₁ : ∀ i j, j < k i → b i j ≤ 1)
    (hb : ∀ i j, j < k i →
      B (p i (j : ℤ)).1 *ᵥ v (p i (j : ℤ)).2 = b i j • v (p i ((j : ℤ)+1)).2)
    (hloss : Tendsto (fun i => (k i : ℝ)⁻¹ * ∑ j ∈ Finset.range (k i), (1-b i j)) F (𝓝 0)) :
    ∃ ν : ProbabilityMeasure (ℤ → L × X),
      (∀ t, MeasurePreserving (shiftPath t) ν.toMeasure ν.toMeasure) ∧
      ∀ᵐ x ∂ν.toMeasure, ∀ t : ℤ, B (x t).1 *ᵥ v (x t).2 = v (x (t+1)).2 := by
  let g := recurrenceResidual B v hv
  have hg : ∀ p, 0 ≤ g p := fun p =>
    le_min zero_le_one (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hcont : Continuous (fun u : X => ∑ i, |v u i|) :=
    continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp hv).abs)
  obtain ⟨C,hC⟩ := (isCompact_univ.image hcont).bddAbove
  have hbound (u : X) : ∑ i, |v u i| ≤ C := hC ⟨u, mem_univ _, rfl⟩
  have hlocal (i : N) (j : ℕ) (hj : j < k i) : g (shiftPath (j : ℤ) (p i)) ≤ (1-b i j)*C := by
    change min 1 (∑ x, |(B (p i (0+(j : ℤ))).1 *ᵥ v (p i (0+(j : ℤ))).2) x -
      v (p i (1+(j : ℤ))).2 x|) ≤ _
    simp only [zero_add, Int.add_comm 1, hb i j hj, Pi.smul_apply, smul_eq_mul]
    apply (min_le_right _ _).trans
    simp_rw [show ∀ x : ℝ, b i j * x - x = (b i j-1)*x from fun x => by ring,
      abs_mul, abs_of_nonpos (sub_nonpos.mpr (hb₁ i j hj)), neg_sub, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hbound _) (sub_nonneg.mpr (hb₁ i j hj))
  have havg : Tendsto (fun i => (k i : ℝ)⁻¹ * ∑ j ∈ Finset.range (k i),
      g (shiftPath (j : ℤ) (p i))) F (𝓝 0) := by
    refine squeeze_zero (g := fun i => ((k i : ℝ)⁻¹ * ∑ j ∈ Finset.range (k i), (1-b i j)) * C) (fun i => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j _ => hg _)) ?_ ?_
    · intro i
      have h := Finset.sum_le_sum (fun j hj => hlocal i j (Finset.mem_range.mp hj))
      rw [← Finset.sum_mul] at h
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg (k i)))
    · simpa only [zero_mul] using hloss.mul_const C
  obtain ⟨ν,hν,hex⟩ := compressed_exact_law F len hfinite k hk hkInf p fill bound
    hfill hmean g hg havg
  refine ⟨ν,hν,hex.mono (fun x hx t => ?_)⟩
  simpa [shiftPath, Int.add_comm 1] using (recurrenceResidual_eq_zero B v hv (shiftPath t x)).mp (hx t)

end Width


