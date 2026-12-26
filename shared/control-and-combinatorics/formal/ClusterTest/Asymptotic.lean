import ClusterTest.Test
import Threshold.Profiles

namespace Journal.ClusterTest

open Journal.Gaussian Journal.Gaussian.Threshold Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

private theorem eventually_test_dominates {a ξ η C K : ℝ}
    (hgap : a ^ 2 + ξ + η < 1) (hC : 0 < C) (hK : 0 < K) :
    ∀ᶠ t in cheapLimit,
      K * t ^ (1 - η) <
        C * (Real.exp (-((a * observationScale t + 1) ^ 2) / 2) * t ^ ξ) := by
  let δ := 1 - η - ξ - a ^ 2
  let z := Real.log (K / C)
  let N := |a| + |z| + 1
  have hδ : 0 < δ := by dsimp [δ]; linarith only [hgap]
  have hN : 0 ≤ N := by unfold N; positivity
  have ht : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ hp hl => ⟨hp, hl⟩⟩
  filter_upwards [ht, observationScale_tendsto.eventually
    (eventually_ge_atTop (max 1 (N / (δ / 2))))] with t ht hR
  let R := observationScale t
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
  have hNR : N ≤ R * (δ / 2) := (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hR)
  have hNR' := mul_le_mul_of_nonneg_right hNR (by linarith : 0 ≤ R)
  have haR := mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith : 0 ≤ R)
  have hzR := le_mul_of_one_le_right (by positivity : 0 ≤ |z| + 1) hR₁
  have hz : z < δ * R ^ 2 / 2 - a * R - 1 / 2 := by
    dsimp [N] at hNR'
    nlinarith only [hNR', haR, hzR, le_abs_self z]
  have hE : K < C * Real.exp (δ * R ^ 2 / 2 - a * R - 1 / 2) := by
    have h : K / C < Real.exp (δ * R ^ 2 / 2 - a * R - 1 / 2) := by
      rw [← Real.exp_log (div_pos hK hC)]
      exact Real.exp_lt_exp.mpr hz
    simpa only [mul_comm C] using (div_lt_iff₀ hC).mp h
  have hrpow (u : ℝ) : t ^ u = Real.exp (-(R ^ 2) / 2 * u) := by
    rw [Real.exp_mul]
    exact congrArg (fun v : ℝ => v ^ u) (tariff_observationScale ht.1 ht.2.le).symm
  have hexp :
      Real.exp (δ * R ^ 2 / 2 - a * R - 1 / 2) * t ^ (1 - η) =
        Real.exp (-((a * R + 1) ^ 2) / 2) * t ^ ξ := by
    rw [hrpow (1 - η), hrpow ξ, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold δ
    ring
  calc
    K * t ^ (1 - η) < (C * Real.exp (δ * R ^ 2 / 2 - a * R - 1 / 2)) * t ^ (1 - η) :=
      mul_lt_mul_of_pos_right hE (Real.rpow_pos_of_pos ht.1 _)
    _ = C * (Real.exp (-((a * R + 1) ^ 2) / 2) * t ^ ξ) := by rw [mul_assoc, hexp]

/-- Uniform exclusion when the sum of the likelihood and source-mass exponents
is below one, using the coarse tracking bound at the physical observation scale. -/
theorem eventually_no_intermediate_distance
    (d : ℕ) (σ : ℝ) {ε ρ ξ η K : ℝ} (hρ : 2 * ρ < ε) (hK : 0 < K)
    (hgap : (1 - ε / 2 + ρ) ^ 2 + ξ + η < 1) :
    ∀ᶠ t in cheapLimit, ∀ (p : DeterministicPolicy d) (A B : Set (Signal d))
      (a b : Signal d) (P q : ℝ),
      MeasurableSet A → MeasurableSet B → 0 < P → 0 ≤ q →
      (∀ x ∈ A, dist (p.sender x) a ≤ ρ * observationScale t) →
      (∀ x ∈ B, dist (p.sender x) b ≤ ρ * observationScale t) →
      ENNReal.ofReal (P * t ^ ξ) ≤ min (sourceLaw d σ A) (sourceLaw d σ B) →
      q ≤ P * t ^ (-η) →
      trackingOn σ p (A ∪ B) ≤ ENNReal.ofReal (K * t * q * (observationScale t) ^ 2) →
      dist a b < ε * observationScale t ∨ (2 - ε) * observationScale t < dist a b := by
  let c := testConstant d * (ε - 2 * ρ) ^ 2
  have hc : 0 < c := mul_pos (testConstant_pos d) (pow_pos (sub_pos.mpr hρ) 2)
  have ht : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ hp _ => hp⟩
  filter_upwards [ht, observationScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_test_dominates hgap hc hK] with t ht hR hdom
  intro p A B a b P q hA hB hP hq ha hb hM hqP htrack
  by_contra! hmid
  let R := observationScale t
  let loss := testConstant d * Real.exp (-(((1 - ε / 2 + ρ) * R + 1) ^ 2) / 2) *
    ((ε - 2 * ρ) * R) ^ 2
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hlow : ENNReal.ofReal (P * t ^ ξ * loss) ≤ trackingOn σ p (A ∪ B) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (mul_le_mul_of_nonneg_right hM zero_le).trans
      (intermediate_tracking_lower σ p hA hB a b hR'.le hρ.le ha hb hmid.1 hmid.2)
  have hbudget : K * t * q * R ^ 2 ≤ (K * t ^ (1 - η)) * (P * R ^ 2) := by
    calc
      _ ≤ K * t * (P * t ^ (-η)) * R ^ 2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqP (by positivity)) (sq_nonneg _)
      _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
        ring
  have hstrict : K * t * q * R ^ 2 < P * t ^ ξ * loss := by
    refine hbudget.trans_lt ((mul_lt_mul_of_pos_right hdom (by positivity : 0 < P * R ^ 2)).trans_eq ?_)
    unfold loss c
    ring
  have hcompare := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ K * t * q * R ^ 2)).mp
    (hlow.trans htrack)
  exact (not_le_of_gt hstrict) hcompare

#print axioms eventually_no_intermediate_distance

end
end Journal.ClusterTest
