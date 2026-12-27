import Network.Entropy
import Network.Robust
import Mathlib.Analysis.Subadditive

namespace Network

open Set Filter MeasureTheory
open scoped ENNReal _root_.Topology

/-- The finite nested metric partitions of 607, Theorem 2. The labels are
    measurable and describe actual atoms of the stated scalar support. -/
structure SeparatedPartitions (K : Set ℝ) where
  size : ℕ → ℕ
  label : (j : ℕ) → ℝ → Fin (size j)
  parent : (j : ℕ) → Fin (size (j+1)) → Fin (size j)
  measurable_label : ∀ j, Measurable (label j)
  on_support : ∀ j x, x ∈ K → parent j (label (j+1) x) = label j x
  lambda : ℝ
  lambda_pos : 0 < lambda
  lambda_lt_one : lambda < 1
  separation : ℝ
  separation_pos : 0 < separation
  diameter : ℝ
  diameter_nonneg : 0 ≤ diameter
  diam_bound : ∀ j x y, x ∈ K → y ∈ K → label j x = label j y →
    dist x y ≤ diameter * lambda^j
  gap_bound : ∀ j x y, x ∈ K → y ∈ K → label j x ≠ label j y →
    separation * lambda^j ≤ dist x y
  branching : ℕ
  branching_pos : 0 < branching
  branch_bound : ∀ j i, (fiberFinset (parent j) i).card ≤ branching

section Measure

variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]

private theorem sum_atom_measures (μ : Measure Ω) {L : Ω → ι} (hL : Measurable L) (S : Finset ι) :
    ∑ i ∈ S, μ (L ⁻¹' {i}) = μ (L ⁻¹' (↑S : Set ι)) :=
  sum_measure_preimage_singleton S (fun i _ => hL (measurableSet_singleton i))

noncomputable def atomMass (μ : Measure Ω) (L : Ω → ι) (i : ι) : ℝ :=
  (μ (L ⁻¹' {i})).toReal

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem atomMass_nonneg (μ : Measure Ω) (L : Ω → ι) (i : ι) :
    0 ≤ atomMass μ L i := ENNReal.toReal_nonneg

theorem atomMass_sum [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → ι} (hL : Measurable L) : ∑ i, atomMass μ L i = 1 := by
  simp only [atomMass, ← ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)]
  rw [sum_atom_measures μ hL]
  simp

end Measure

variable {K : Set ℝ} (T : SeparatedPartitions K) (μ : Measure ℝ)

private theorem partition_mass_of_map (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℕ} {la : ℝ → Fin a} {lb : ℝ → Fin b} (hla : Measurable la)
    {f : Fin a → Fin b} (he : ∀ᵐ x ∂μ, f (la x) = lb x) :
    marginalMass (atomMass μ la) f = atomMass μ lb := by
  funext i
  rw [marginalMass]
  simp only [atomMass, ← ENNReal.toReal_sum (fun a _ => measure_ne_top μ _)]
  rw [sum_atom_measures μ hla]
  congr 1
  apply measure_congr
  filter_upwards [he] with x hx
  change (la x ∈ fiberFinset f i) ↔ (lb x = i)
  simp [fiberFinset, hx]

theorem partition_mass_parent [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0) (j : ℕ) :
    marginalMass (atomMass μ (T.label (j+1))) (T.parent j) = atomMass μ (T.label j) := by
  have ha : ∀ᵐ x ∂μ, x ∈ K := mem_ae_iff.mpr hμ
  exact partition_mass_of_map μ (T.measurable_label _) (ha.mono (T.on_support j))

noncomputable def partitionEntropy (j : ℕ) : ℝ :=
  shannonBits (atomMass μ (T.label j))

theorem partition_entropy_step [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0) (j : ℕ) :
    0 ≤ partitionEntropy T μ (j+1) - partitionEntropy T μ j ∧
      partitionEntropy T μ (j+1) - partitionEntropy T μ j ≤ Real.logb 2 T.branching := by
  have h := shannonBits_branch_bound (atomMass μ (T.label (j+1))) (T.parent j)
    (atomMass_nonneg _ _) (atomMass_sum μ (T.measurable_label (j+1)))
    T.branching T.branching_pos (T.branch_bound j)
  rw [partition_mass_parent T μ hμ] at h
  exact h

/-- The conditional entropy of the fine partition given the coarse partition is
    their entropy difference, since the labels are nested. -/
noncomputable def windowEntropy (n m : ℕ) : ℝ :=
  partitionEntropy T μ (n+m) - partitionEntropy T μ n

def partitionAncestor (n : ℕ) : (m : ℕ) → Fin (T.size (n+m)) → Fin (T.size n)
  | 0 => id
  | m+1 => partitionAncestor n m ∘ T.parent (n+m)

theorem partition_ancestor_on_support (n m : ℕ) {x : ℝ} (hx : x ∈ K) :
    partitionAncestor T n m (T.label (n+m) x) = T.label n x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (congrArg (partitionAncestor T n m) (T.on_support (n+m) x hx)).trans ih

theorem partition_ancestor_branch_bound (n m : ℕ) (j : Fin (T.size n)) :
    (fiberFinset (partitionAncestor T n m) j).card ≤ T.branching^m := by
  classical
  induction m with
  | zero =>
    have h : fiberFinset (partitionAncestor T n 0) j = {j} := by
      ext i
      simp only [mem_fiberFinset, partitionAncestor, id_eq, Finset.mem_singleton]
    simp [h]
  | succ m ih =>
    let S := fiberFinset (partitionAncestor T n m) j
    have he : fiberFinset (partitionAncestor T n (m+1)) j =
        S.biUnion (fiberFinset (T.parent (n+m))) := by
      ext i
      simp only [Finset.mem_biUnion, S, mem_fiberFinset, partitionAncestor, Function.comp_apply]
      constructor
      · intro hi
        exact ⟨T.parent (n+m) i, hi, rfl⟩
      · rintro ⟨k, hk, hi⟩
        rw [hi]
        exact hk
    rw [he, pow_succ]
    exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => T.branch_bound (n+m) i).trans
      (by simpa [S] using Nat.mul_le_mul_right T.branching ih))

/-- A window is conditional Shannon entropy, with actual normalized child
    probabilities in each parent fiber. -/
theorem window_entropy_conditional [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0) (n m : ℕ) :
    windowEntropy T μ n m = (∑ j, atomMass μ (T.label n) j *
      fiberEntropy (atomMass μ (T.label (n+m))) (partitionAncestor T n m) j) / Real.log 2 := by
  have ha : ∀ᵐ x ∂μ, x ∈ K := mem_ae_iff.mpr hμ
  have hm := partition_mass_of_map μ (T.measurable_label (n+m))
    (ha.mono fun x hx => partition_ancestor_on_support T n m hx)
  unfold windowEntropy partitionEntropy shannonBits
  rw [← sub_div, shannon_chain_rule _ (partitionAncestor T n m) (atomMass_nonneg _ _),
    hm, add_sub_cancel_left]

theorem window_entropy_bounds [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0) (n m : ℕ) :
    0 ≤ windowEntropy T μ n m ∧ windowEntropy T μ n m ≤ (m : ℝ) * Real.logb 2 T.branching := by
  induction m with
  | zero => simp [windowEntropy]
  | succ m ih =>
    have h := partition_entropy_step T μ hμ (n+m)
    change 0 ≤ partitionEntropy T μ (n + m + 1) - partitionEntropy T μ n ∧
      partitionEntropy T μ (n + m + 1) - partitionEntropy T μ n ≤
        (↑(m+1) : ℝ) * Real.logb 2 T.branching
    rcases ih with ⟨hlo,hhi⟩
    unfold windowEntropy at hlo hhi
    push_cast
    constructor <;> linarith [h.1,h.2]

noncomputable def maximalWindowEntropy (m : ℕ) : ℝ := ⨆ n, windowEntropy T μ n m

theorem maximal_window_ge [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0) (n m : ℕ) :
    windowEntropy T μ n m ≤ maximalWindowEntropy T μ m :=
  le_ciSup ⟨_, forall_mem_range.mpr fun n => (window_entropy_bounds T μ hμ n m).2⟩ n

theorem maximal_window_subadditive [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0) :
    Subadditive (maximalWindowEntropy T μ) := by
  intro m k
  apply ciSup_le
  intro n
  have he : windowEntropy T μ n (m+k) =
      windowEntropy T μ n m + windowEntropy T μ (n+m) k := by
    simp only [windowEntropy, Nat.add_assoc]
    ring
  rw [he]
  exact add_le_add (maximal_window_ge T μ hμ n m) (maximal_window_ge T μ hμ (n+m) k)

noncomputable def windowScaleBits : ℝ := Real.logb 2 (1/T.lambda)

theorem windowScaleBits_pos : 0 < windowScaleBits T :=
  Real.logb_pos (by norm_num) ((lt_div_iff₀ T.lambda_pos).mpr (by simpa using T.lambda_lt_one))

noncomputable def slidingDimension [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0) : ℝ :=
  (maximal_window_subadditive T μ hμ).lim / windowScaleBits T

theorem slidingDimension_tendsto [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0) :
    Tendsto (fun m : ℕ => maximalWindowEntropy T μ m / ((m : ℝ) * windowScaleBits T))
      atTop (𝓝 (slidingDimension T μ hμ)) := by
  have hb : BddBelow (range fun m : ℕ => maximalWindowEntropy T μ m / (m : ℝ)) :=
    ⟨0, forall_mem_range.mpr fun m => div_nonneg
      ((window_entropy_bounds T μ hμ 0 m).1.trans (maximal_window_ge T μ hμ 0 m))
      (Nat.cast_nonneg _)⟩
  simp only [slidingDimension, ← div_div]
  exact ((maximal_window_subadditive T μ hμ).tendsto_lim hb).div_const _

/-- After choosing a chunk size sufficiently large, the entropy budget holds
    simultaneously at every depth. The depth is quantified inside the bound. -/
theorem sliding_entropy_uniform_budget [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      windowEntropy T μ n m ≤ (slidingDimension T μ hμ + ε) * ((m : ℝ) * windowScaleBits T) := by
  have hlim := slidingDimension_tendsto T μ hμ
  have hlarge := hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [hlarge, eventually_gt_atTop (0 : ℕ)] with m hm hm₀
  have hmul : 0 < (m : ℝ) * windowScaleBits T := mul_pos (by exact_mod_cast hm₀) (windowScaleBits_pos T)
  intro n
  exact (maximal_window_ge T μ hμ n m).trans ((div_lt_iff₀ hmul).mp hm).le

#print axioms Network.partition_mass_parent
#print axioms Network.maximal_window_subadditive
#print axioms Network.slidingDimension_tendsto
#print axioms Network.sliding_entropy_uniform_budget
#print axioms Network.window_entropy_conditional

end Network
