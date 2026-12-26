
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace Journal.Gaussian

open Set

/-- Numbering of a closed code. At positive separation the numbering is injective. -/
def ClosedCode {E : Type*} [PseudoMetricSpace E] (S : Set E) (sep : ℝ)
    {n : ℕ} (code : Fin n → E) : Prop :=
  (∀ i, code i ∈ S) ∧ ∀ ⦃i j⦄, i ≠ j → sep ≤ dist (code i) (code j)

theorem ClosedCode.weaken {E : Type*} [PseudoMetricSpace E] {S : Set E}
    {sep sep' : ℝ} {n : ℕ} {code : Fin n → E}
    (h : ClosedCode S sep code) (hsep : sep' ≤ sep) : ClosedCode S sep' code :=
  ⟨h.1, by intro i j hij; exact hsep.trans (h.2 hij)⟩

/-- Fixed-cardinality closed codes cannot appear at arbitrarily small relaxations
of an infeasible distance threshold on a compact set. -/
theorem compact_closedCode_gap {E : Type*} [MetricSpace E] {S : Set E}
    (hS : IsCompact S) {n : ℕ} (hn : 2 ≤ n) {sep : ℝ}
    (hno : ¬ ∃ code : Fin n → E, ClosedCode S sep code) :
    ∃ cutoff < sep, ¬ ∃ code : Fin n → E, ClosedCode S cutoff code := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · refine ⟨sep - 1, by linarith, ?_⟩
    rintro ⟨code, hc⟩
    exact hc.1 ⟨0, by omega⟩
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 ≠ ij.2)
  have hpairs : pairs.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [pairs, Fin.ext_iff]
  let clearance (f : Fin n → E) : ℝ :=
    pairs.inf' hpairs (fun ij => dist (f ij.1) (f ij.2))
  have hclearance : Continuous clearance := by
    refine Continuous.finset_inf'_apply hpairs (fun ij _ => ?_)
    exact (continuous_apply ij.1).dist (continuous_apply ij.2)
  let family : Set (Fin n → E) := Set.pi Set.univ (fun _ => S)
  have hfamily : IsCompact family := isCompact_univ_pi (fun _ => hS)
  have hnonempty : family.Nonempty := ⟨fun _ => x, fun _ _ => hx⟩
  have hiff (f : Fin n → E) (hf : f ∈ family) (a : ℝ) :
      ClosedCode S a f ↔ a ≤ clearance f := by
    constructor
    · intro h
      apply Finset.le_inf'
      intro ij hij
      exact h.2 (Finset.mem_filter.mp hij).2
    · intro h
      refine ⟨fun i => hf i (Set.mem_univ i), ?_⟩
      intro i j hij
      have hijPair : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      exact h.trans (Finset.inf'_le (fun ij => dist (f ij.1) (f ij.2)) hijPair)
  obtain ⟨best, hbest, hmax⟩ :=
    hfamily.exists_isMaxOn hnonempty hclearance.continuousOn
  have hstrict : clearance best < sep := by
    by_contra! h
    exact hno ⟨best, (hiff best hbest sep).mpr h⟩
  obtain ⟨cutoff, hlo, hhi⟩ := exists_between hstrict
  refine ⟨cutoff, hhi, ?_⟩
  rintro ⟨code, hc⟩
  have hcode : code ∈ family := fun i _ => hc.1 i
  exact (not_le_of_gt hlo) (((hiff code hcode cutoff).mp hc).trans (hmax hcode))

/-- The leading physical radius a* in r2. -/
noncomputable def signalRadius (σ : ℝ) : ℝ := 8 * σ ^ 2 / (4 * σ ^ 2 - 1)

theorem signalRadius_gt_two {σ : ℝ} (hσ : 1 / 2 < σ) : 2 < signalRadius σ := by
  have hden : 0 < 4 * σ ^ 2 - 1 := by nlinarith
  unfold signalRadius
  rw [lt_div_iff₀ hden]
  linarith

/-- The right-hand radius neighborhood is reached for every sufficiently large
fixed source standard deviation. -/
theorem signalRadius_eventually_in_right_neighborhood {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ₀ > (1 : ℝ) / 2, ∀ σ > σ₀, 2 < signalRadius σ ∧ signalRadius σ < 2 + δ := by
  have hquot : 0 < 2 / δ := div_pos (by norm_num) hδ
  refine ⟨1 + 2 / δ, by linarith, fun σ hσ => ⟨signalRadius_gt_two (by linarith), ?_⟩⟩
  have hσ1 : 1 < σ := by linarith
  have hσpos : 0 ≤ σ := by linarith
  have hσsub : 0 ≤ σ - 1 := by linarith
  have hσσ : σ ≤ σ ^ 2 := by nlinarith only [mul_nonneg hσpos hσsub]
  have hden : 2 / δ < 4 * σ ^ 2 - 1 := by linarith
  have hmul := (div_lt_iff₀ hδ).mp hden
  unfold signalRadius
  rw [div_lt_iff₀ (hquot.trans hden)]
  linarith [show 8 * σ ^ 2 < 2 * (4 * σ ^ 2 - 1) + (4 * σ ^ 2 - 1) * δ by
    nlinarith only [hmul]]

/-- The compactness step of r2 §7.1, isolated from the kissing-number input.
The 24-point and no-25-point facts in the hypotheses are statements about the
closed chord-one code on the unit sphere. -/
theorem four_dimensional_code_stability
    (h24 : ∃ code : Fin 24 → EuclideanSpace ℝ (Fin 4),
      ClosedCode (Metric.sphere 0 1) 1 code)
    (h25 : ¬ ∃ code : Fin 25 → EuclideanSpace ℝ (Fin 4),
      ClosedCode (Metric.sphere 0 1) 1 code) :
    ∃ σ₀ > (1 : ℝ) / 2, ∀ σ > σ₀,
      (∃ code : Fin 24 → EuclideanSpace ℝ (Fin 4),
        ClosedCode (Metric.sphere 0 1) (2 / signalRadius σ) code) ∧
      (¬ ∃ code : Fin 25 → EuclideanSpace ℝ (Fin 4),
        ClosedCode (Metric.sphere 0 1) (2 / signalRadius σ) code) := by
  obtain ⟨cutoff, hc, hno⟩ :=
    compact_closedCode_gap (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (n := 25) (by decide) h25
  let δ := 1 - cutoff
  have hδ : 0 < δ := sub_pos.mpr hc
  obtain ⟨σ₀, hσ₀, hnear⟩ := signalRadius_eventually_in_right_neighborhood hδ
  refine ⟨σ₀, hσ₀, fun σ hσ => ?_⟩
  obtain ⟨hlo, hhi⟩ := hnear σ hσ
  have hpos : 0 < signalRadius σ := by linarith
  have hchord : 2 / signalRadius σ ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  obtain ⟨code, hcode⟩ := h24
  refine ⟨⟨code, hcode.weaken hchord⟩, ?_⟩
  have hcut : cutoff ≤ 2 / signalRadius σ := by
    rw [le_div_iff₀ hpos]
    by_cases hnonpos : cutoff ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hnonpos hpos.le).trans (by norm_num)
    · have hmul := mul_le_mul_of_nonneg_left hhi.le (le_of_lt (lt_of_not_ge hnonpos))
      dsimp [δ] at hmul
      nlinarith [sq_nonneg cutoff]
  rintro ⟨f, hf⟩
  exact hno ⟨f, hf.weaken hcut⟩

#print axioms compact_closedCode_gap
#print axioms signalRadius_eventually_in_right_neighborhood
#print axioms four_dimensional_code_stability

end Journal.Gaussian
