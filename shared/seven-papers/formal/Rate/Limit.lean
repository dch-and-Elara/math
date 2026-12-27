import Rate.Gap
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Rate
open Filter
open scoped Topology

/-- A sequence whose exponential base converges to the reference value
has vanishing density for every width that admits a uniform gap. -/
theorem vanish {τ : ℝ} (n : ℕ → ℕ) (size d : ℕ → ℝ)
    (hn : Tendsto n atTop atTop) (hs : ∀ j, 0 ≤ size j) (hd : ∀ j, 0 ≤ d j)
    (hgap : ∀ δ : ℝ, 0 < δ → ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < τ ∧
       ∀ j, δ ≤ d j → size j ≤ C * R^(n j))
    (hrate : Tendsto (fun j => (size j) ^ ((n j : ℝ)⁻¹)) atTop (𝓝 τ)) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨C,R,_,hR,hRτ,h⟩ := hgap δ hδ
  obtain ⟨s,hrs,hst⟩ := exists_between hRτ
  have hratio : 1 < s / R := (one_lt_div hR).mpr hrs
  have hlarge := (tendsto_pow_atTop_atTop_of_one_lt hratio).comp hn
  filter_upwards [hlarge.eventually (eventually_gt_atTop C),
    hrate.eventually (lt_mem_nhds hst), hn.eventually (eventually_gt_atTop 0)] with j hj ht hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hd j)]
  by_contra! hδ'
  have hlow : C * R^(n j) < s^(n j) := by
    rw [← lt_div_iff₀ (pow_pos hR _),← div_pow]
    exact hj
  have hup : s^(n j) ≤ size j := by
    have hne : (n j : ℝ) ≠ 0 := by positivity
    calc
      _ ≤ ((size j)^((n j : ℝ)⁻¹))^(n j) :=
        pow_le_pow_left₀ (hR.trans hrs).le ht.le _
      _ = _ := by rw [← Real.rpow_mul_natCast (hs _),inv_mul_cancel₀ hne,Real.rpow_one]
  exact hlow.not_ge (hup.trans (h j hδ'))

#print axioms vanish
end Rate
