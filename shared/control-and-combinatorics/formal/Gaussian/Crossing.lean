import Gaussian.MassLower
import Exclusion.Geometry

namespace Journal.Gaussian
open Comparison Filter Threshold MeasureTheory Set
open scoped Topology

variable {d : ℕ}
set_option maxHeartbeats 600000

noncomputable def criticalHeight (σ x : ℝ) := 1 + Real.sqrt (1 + x^2 / σ^2)

theorem height_at_crossing {σ : ℝ} (hs : 1/2 < σ) :
    criticalHeight σ (signalRadius σ / 2) = signalRadius σ := by
  have hp : 0 < σ := by linarith
  have he : (signalRadius σ / 2)^2 / σ^2 = rareSlope σ ^ 2 := by
    rw [← sourceSlope_height]
    field_simp
  have hc : 0 ≤ crossoverSlope σ := by unfold crossoverSlope; linarith [signalRadius_gt_two hs]
  unfold criticalHeight
  rw [he, ← crossover_identity hs,Real.sqrt_sq hc]
  unfold crossoverSlope
  ring

theorem height_mono {σ x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    criticalHeight σ x ≤ criticalHeight σ y := by
  unfold criticalHeight
  gcongr

theorem height_lipschitz {σ x y : ℝ} (hp : 0 < σ) (hxy : x ≤ y) :
    criticalHeight σ y ≤ criticalHeight σ x + (y-x)/σ := by
  let r := Real.sqrt (1+x^2/σ^2)
  have h : x/σ ≤ r := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    linarith
  have hr : r^2 = 1+x^2/σ^2 := Real.sq_sqrt (by positivity)
  have hδ := div_nonneg (sub_nonneg.mpr hxy) hp.le
  have he : (y/σ)^2 = (x/σ + (y-x)/σ)^2 := by ring
  rw [div_pow y] at he
  have hu : Real.sqrt (1+y^2/σ^2) ≤ r + (y-x)/σ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (Real.sqrt_nonneg _) hδ,?_⟩
    have h' := mul_le_mul_of_nonneg_right h hδ
    rw [he]
    have hx' : (x/σ)^2 = x^2/σ^2 := div_pow _ _ _
    nlinarith only [hr,h',hx']
  unfold criticalHeight
  change 1 + _ ≤ 1 + r + _
  linarith only [hu]

theorem below_crossing_gap {σ ε x : ℝ} (hs : 1/2 < σ) (he : 0 < ε)
    (hx' : x ≤ signalRadius σ / 2 - ε) :
    2*x + (2 - 1/σ)*ε ≤ criticalHeight σ x := by
  have hp : 0 < σ := by linarith
  have hc := height_lipschitz hp (show x ≤ signalRadius σ / 2 by linarith)
  rw [height_at_crossing hs] at hc
  have hm : 0 ≤ 2-1/σ := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have hh := mul_le_mul_of_nonneg_left (show ε ≤ signalRadius σ / 2 - x by linarith) hm
  rw [div_eq_mul_inv (signalRadius σ / 2 - x)] at hc
  simp only [div_eq_mul_inv] at hc hh ⊢
  linarith only [hc,hh]

/-- Closed bad pairs below the crossing, with half the strict gap as slack. -/
def subcriticalPairs (d : ℕ) (σ η ε : ℝ) : Set (SenderMark d) :=
  {m | η ≤ ‖m.1‖ ∧ ‖m.1‖ ≤ signalRadius σ / 2 - ε ∧
    1/8 ≤ ‖m.2‖ ∧ ‖m.2‖ ≤ 2*‖m.1‖ + (2 - 1/σ)*ε/2}

theorem subcritical_compact (d : ℕ) (σ η ε : ℝ) :
    IsCompact (subcriticalPairs d σ η ε) := by
  let L := signalRadius σ / 2 - ε
  have h := (isCompact_closedBall (0 : Signal d) L).prod
    (isCompact_closedBall (0 : Signal d) (2*L+(2-1/σ)*ε/2))
  apply h.of_isClosed_subset
  · unfold subcriticalPairs
    simp only [Set.ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le | fun_prop
  · rintro ⟨x,u⟩ ⟨_,hx,_,hu⟩
    simp only [prodMk_mem_set_prod_eq,Metric.mem_closedBall,dist_zero_right]
    exact ⟨hx,hu.trans (by dsimp [L] at *; linarith)⟩

theorem subcritical_bad {σ η ε : ℝ} (hs : 1/2 < σ) (hη : 0 < η) (hε : 0 < ε)
    {m : SenderMark d} (hm : m ∈ subcriticalPairs d σ η ε) :
    0 < ‖m.1‖ ∧ 0 < ‖m.2‖ ∧ ‖m.2‖ < criticalHeight σ ‖m.1‖ := by
  obtain ⟨hx,hx',hu,hu'⟩ := hm
  have hp : 0 < σ := by linarith
  have hm : 0 < 2-1/σ := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  refine ⟨hη.trans_le hx,by linarith only [hu],?_⟩
  have hg := below_crossing_gap hs hε hx'
  linarith only [hg,hu',mul_pos hm hε]

#print axioms subcritical_bad
#print axioms subcritical_compact
end Journal.Gaussian
