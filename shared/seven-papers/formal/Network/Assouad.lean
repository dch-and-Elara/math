import Network.Tangents
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Network

open Set

/-- Uniform local covering bound, with closed balls of arbitrary real centers. -/
def AssouadCover (K : Set ℝ) (u : ℝ) : Prop :=
  ∃ A > (0 : ℝ), ∀ x ∈ K, ∀ R r : ℝ, 0 < r → r < R →
    ∃ centers : Finset ℝ, (centers.card : ℝ) ≤ A * (R / r) ^ u ∧
      ∀ z ∈ K ∩ Metric.closedBall x R, ∃ c ∈ centers, dist z c ≤ r

noncomputable def assouadDim (K : Set ℝ) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ AssouadCover K u}

/-- The one-sided approximation consequence of an interval weak tangent.
    Fraser–Yu, arXiv:1611.06960v2, Theorem 2.4 (3 ⇒ 6), supplies this at dimension one. -/
def IntervalWeakApproximation (K : Set ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ a : ℝ, ∃ r > (0 : ℝ),
    ∀ y ∈ Icc (-1 : ℝ) 1, ∃ z ∈ K, dist (a + r * y) z ≤ r * ε

theorem center_interval_approximation {K : Set ℝ} (h : IntervalWeakApproximation K) :
    FineIntervalPatches K := by
  intro ε he
  let δ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδ₁ : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨a, r, hr, ha⟩ := h δ hδ
  obtain ⟨c, hc, hca⟩ := ha 0 (by norm_num)
  simp only [mul_zero, add_zero] at hca
  refine ⟨c, hc, r / 2, by positivity, fun y hy => ?_⟩
  obtain ⟨z, hz, hzd⟩ := ha (y / 2) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨z, hz, ?_⟩
  have hrew : r * (y / 2) = (r / 2) * y := by ring
  rw [hrew] at hzd
  calc
    _ ≤ dist (c + (r / 2) * y) (a + (r / 2) * y) + dist (a + (r / 2) * y) z :=
      dist_triangle _ _ _
    _ ≤ r * δ + r * δ := add_le_add (by rwa [dist_add_right, dist_comm]) hzd
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hδε hr.le]

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- Conditional only on the stated external weak-tangent theorem. This is the
    fixed-dimension sup-norm clause of 607, Theorem 1. -/
theorem assouad_one_finite
    (fraserYu : ∀ K : Set ℝ, K.Nonempty → IsCompact K → assouadDim K = 1 →
      IntervalWeakApproximation K)
    {K : Set ℝ} (hne : K.Nonempty) (hcompact : IsCompact K) (hdim : assouadDim K = 1)
    (L : Fin n → NNReal) :
    (∃ f : Analog G d b, Exact G K f ∧ Gains G L f) ↔
      (∃ g : Linear G d b, Exact G univ (fun v => g v) ∧ ∀ v, ‖g v‖ ≤ (L v : ℝ)) := by
  constructor
  · rintro ⟨f, hf, hg⟩
    exact interval_patch_linearize G (center_interval_approximation (fraserYu K hne hcompact hdim))
      f hf hg
  · rintro ⟨g, hg, hL⟩
    refine ⟨fun v => g v, (linear_restrict G g hg K).1, fun v => ?_⟩
    exact ContinuousLinearMap.lipschitzWith_of_opNorm_le (hL v)

#print axioms Network.center_interval_approximation
#print axioms Network.assouad_one_finite

end Network
