import Profitable.Events
import Gaussian.Exclusion
import SourceUpper.Tail

namespace Journal.Profitable

open Gaussian Coarse Comparison Exclusion SourceUpper MeasureTheory Metric Set

noncomputable section

variable {d : ℕ}

/-- The compact enlargement of the exceptional scaled pairs after the
outer source tail has been removed. -/
def badPairs (d : ℕ) (σ η ε : ℝ) : Set (SenderMark d) :=
  {m | η ≤ ‖m.1‖ ∧ ‖m.1‖ ≤ signalRadius σ / 2 + ε ∧
    1 / 8 ≤ ‖m.2‖ ∧ ‖m.2‖ ≤ 2 * ‖m.1‖ ∧
    (‖m.1‖ ≤ signalRadius σ / 2 - ε ∨ ‖m.2‖ ≤ signalRadius σ - 3 * ε)}

theorem badPairs_compact (d : ℕ) (σ η ε : ℝ) : IsCompact (badPairs d σ η ε) := by
  let M := signalRadius σ / 2 + ε
  have hbox := (isCompact_closedBall (0 : Signal d) M).prod
    (isCompact_closedBall (0 : Signal d) (2 * M))
  apply hbox.of_isClosed_subset
  · unfold badPairs
    simp only [Set.ofPred_and, Set.ofPred_or]
    repeat' first | apply IsClosed.inter | apply IsClosed.union | apply isClosed_le <;> fun_prop
  · rintro ⟨x, u⟩ ⟨_, hx, _, hu, _⟩
    simp only [prodMk_mem_set_prod_eq, mem_closedBall, dist_zero_right]
    exact ⟨hx, hu.trans (mul_le_mul_of_nonneg_left hx (by norm_num))⟩

/-- Closed cutoffs retain a strict gap to the exclusion height. -/
theorem badPairs_strict {σ η ε : ℝ} (hσ : 1 / 2 < σ) (hη : 0 < η)
    (hε : 0 < ε) (hε₁ : ε < 1 / 8) {m : SenderMark d} (hm : m ∈ badPairs d σ η ε) :
    0 < ‖m.1‖ ∧ 0 < ‖m.2‖ ∧ ‖m.2‖ < criticalHeight σ ‖m.1‖ := by
  obtain ⟨hx, _, hu, hu₂, hbad⟩ := hm
  have hσ₀ : 0 < σ := by linarith
  refine ⟨hη.trans_le hx, (by norm_num : (0 : ℝ) < 1 / 8).trans_le hu, ?_⟩
  by_cases hlow : ‖m.1‖ ≤ signalRadius σ / 2 - ε
  · have hg := below_crossing_gap hσ hε hlow
    have hp : 0 < (2 - 1 / σ) * ε := by
      apply mul_pos _ hε
      rw [sub_pos]
      exact (div_lt_iff₀ hσ₀).mpr (by linarith)
    linarith only [hg, hp, hu₂]
  · have hshort : ‖m.2‖ ≤ signalRadius σ - 3 * ε := hbad.resolve_left hlow
    let L := signalRadius σ / 2 - ε
    have hL : 0 ≤ L := by dsimp [L]; linarith [signalRadius_gt_two hσ]
    have hmono := height_mono (σ := σ) hL (le_of_lt (lt_of_not_ge hlow))
    have hlip := height_lipschitz hσ₀ (show L ≤ signalRadius σ / 2 from sub_le_self _ hε.le)
    rw [height_at_crossing hσ, show (signalRadius σ / 2 - L) / σ = ε / σ by
      congr 1; dsimp [L]; ring] at hlip
    have hslack : ε / σ < 2 * ε :=
      (div_lt_iff₀ hσ₀).mpr (by nlinarith [mul_pos (show 0 < σ - 1 / 2 by linarith) hε])
    linarith only [hshort, hmono, hlip, hslack, hε]

private theorem scaledPair_norms {R : ℝ} (hR : 0 < R) (m : SenderMark d) :
    ‖(scaledPair R m).1‖ = ‖m.1‖ / R ∧ ‖(scaledPair R m).2‖ = ‖m.2‖ / R := by
  constructor <;>
    simp only [scaledPair, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_eq_inv_mul]

/-- Every exceptional physical transcript is either in the outer source
tail or maps into the compact subcritical set. The physical lower bound on
the action is supplied by the discarded displacement condition. -/
theorem exceptionalEvent_subset_tail_union {σ η ε t : ℝ}
    (hR : 0 < observationScale t)
    (ha : |affineSlope σ t| * (signalRadius σ / 2 + ε) ≤ 1 / 8) :
    exceptionalEvent d σ η ε t ⊆
      transcriptTail d (signalRadius σ / 2 + ε) t ∪ rarePairEvent σ t (badPairs d σ η ε) := by
  intro s hs
  let R := observationScale t
  let M := signalRadius σ / 2 + ε
  obtain ⟨hp, hbad⟩ := mem_exceptionalEvent.mp hs
  obtain ⟨hD, hx, hpositive⟩ := mem_profitableEvent.mp hp
  by_cases htail : M * R ≤ ‖s.1.1‖
  · exact Or.inl htail
  have hx₁ : ‖s.1.1‖ ≤ M * R := (lt_of_not_ge htail).le
  have hu₀ := scaled_signal_lower hR ha hD hx₁
  have hu₂ : ‖s.2.1‖ ≤ 2 * ‖s.1.1‖ := (positive_effort_norms hpositive).2.le
  refine Or.inr ⟨hD, ?_⟩
  change scaledPair R (senderMark s) ∈ badPairs d σ η ε
  have hnorm := scaledPair_norms hR (senderMark s)
  simp only [badPairs, Set.mem_ofPred_eq]
  rw [hnorm.1, hnorm.2]
  refine ⟨(le_div_iff₀ hR).mpr hx, (div_le_iff₀ hR).mpr hx₁, (le_div_iff₀ hR).mpr (by
    change 1 / 8 * observationScale t ≤ ‖s.2.1‖
    linarith only [hu₀]),
    ?_, ?_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hu₂ hR.le
  · rcases hbad with hlo | hhi | hshort
    · exact Or.inl ((div_le_iff₀ hR).mpr hlo.le)
    · exact (not_lt_of_ge hx₁ hhi).elim
    · exact Or.inr ((div_le_iff₀ hR).mpr hshort.le)

end

end Journal.Profitable
