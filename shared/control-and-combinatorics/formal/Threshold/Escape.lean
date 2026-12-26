import Threshold.Profiles
import Gaussian.ScalarEscape

namespace Journal.Gaussian.Threshold

open Filter
open scoped Topology

def scalarSize (x z : ℝ) : ℝ := 1 + |x| + |z|

theorem scalarSize_ge_one (x z : ℝ) : 1 ≤ scalarSize x z := by
  unfold scalarSize
  linarith [abs_nonneg x, abs_nonneg z]

theorem tinyMass_uniform {A η δ : ℝ} (hA : 0 < A) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ x z : ℝ, x ≤ -(δ * R ^ 2) → |z| ≤ R ^ 2 →
      A * Real.exp x * scalarSize x z < η := by
  let B := 1 + δ⁻¹
  have ht : Tendsto (fun u : ℝ => A * (Real.exp (-u) + B * (u * Real.exp (-u)))) atTop (𝓝 0) := by
    have hm : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa only [mul_zero, add_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.add (hm.const_mul B)).const_mul A
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 η hη)
  filter_upwards [eventually_ge_atTop (max 1 (T / δ))] with R hR
  intro x z hx hz
  have hR₁ := (le_max_left 1 (T / δ)).trans hR
  have hRT := (le_max_right 1 (T / δ)).trans hR
  have hTδ : T ≤ δ * R := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hRT
  have hR₂ : R ≤ R ^ 2 := by nlinarith only [mul_nonneg (show 0 ≤ R from by linarith) (show 0 ≤ R - 1 from by linarith)]
  have hTx : T ≤ -x := hTδ.trans ((mul_le_mul_of_nonneg_left hR₂ hδ.le).trans (by linarith))
  have hx0 : x ≤ 0 := by nlinarith only [hx, mul_nonneg hδ.le (sq_nonneg R)]
  have hz' : |z| ≤ (-x) / δ := hz.trans ((le_div_iff₀ hδ).mpr (by nlinarith only [hx]))
  have hsize : scalarSize x z ≤ 1 + B * (-x) := by
    unfold scalarSize
    rw [abs_of_nonpos hx0]
    dsimp [B]
    rw [add_mul, one_mul, mul_comm δ⁻¹, ← div_eq_mul_inv]
    linarith
  calc
    _ ≤ A * Real.exp x * (1 + B * (-x)) :=
      mul_le_mul_of_nonneg_left hsize (mul_pos hA (Real.exp_pos _)).le
    _ = A * (Real.exp (-(-x)) + B * ((-x) * Real.exp (-(-x)))) := by simp; ring
    _ < η := hT _ hTx

/-- A positive contribution bounds the logarithmic mass and the displacement. The two
errors allowed here are the slope error in the effort and the exponent error in the
penalty. The Gaussian estimates discharge both errors in the application. -/
theorem escape_compact {C θ A D η : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ)
    (hgap : 0 < θ * (C + 1) - 1) (hA : 0 < A) (hD : 0 < D) (hη : 0 < η) (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ > 0, ∃ T : ℝ, ∀ x z E J : ℝ,
      C * x + z ≤ M + δ * scalarSize x z →
      E ≤ A * Real.exp x * scalarSize x z →
      D * Real.exp (θ * (x - z) - δ * scalarSize x z) ≤ J →
      η ≤ E - J → scalarSize x z ≤ T := by
  obtain ⟨k, hk, B, hB, hbound⟩ := scalarEscape_exponent_gap hC hθ hgap
  let δ := k / (2 * (B + 1))
  have hδ : 0 < δ := div_pos hk (by linarith)
  have hbalance : (B + 1) * δ = k / 2 := by
    dsimp [δ]
    field_simp [show B + 1 ≠ 0 by linarith]
  let F := B * (|Real.log (η / A)| + M) + |Real.log A - Real.log D| + k
  have hsmall : Tendsto (fun l : ℝ => (B + 1) * (Real.log l / l) + F * l⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (log_div_tendsto.const_mul (B + 1)).add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul F)
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_order.mp hsmall).2 (k / 2) (by positivity))
  refine ⟨δ, hδ, T, ?_⟩
  intro x z E J hpot hE hJ hnet
  let L := scalarSize x z
  have hL1 : 1 ≤ L := scalarSize_ge_one x z
  have hL : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hJpos : 0 < J := (mul_pos hD (Real.exp_pos _)).trans_le hJ
  have hm : η / A ≤ Real.exp x * L := by
    apply (div_le_iff₀ hA).mpr
    nlinarith only [hE, hnet, hJpos]
  have hmlog := Real.log_le_log (div_pos hη hA) hm
  rw [Real.log_mul (Real.exp_pos _).ne' hL.ne', Real.log_exp] at hmlog
  have hneg : max (-x) 0 ≤ Real.log L + |Real.log (η / A)| := by
    apply max_le
    · linarith [neg_abs_le (Real.log (η / A))]
    · positivity
  have hpen := hJ.trans (show J ≤ A * Real.exp x * L by linarith only [hnet, hη, hE])
  have hlogpen := Real.log_le_log (mul_pos hD (Real.exp_pos _)) hpen
  rw [Real.log_mul hD.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (mul_pos hA (Real.exp_pos _)).ne' hL.ne', Real.log_mul hA.ne' (Real.exp_pos _).ne',
    Real.log_exp] at hlogpen
  have hsep := hbound x z (M + δ * L) (by positivity) hpot
  have hbl : B * (max (-x) 0) ≤ B * (Real.log L + |Real.log (η / A)|) :=
    mul_le_mul_of_nonneg_left hneg hB.le
  have hnorm : |x| + |z| = L - 1 := by dsimp [L, scalarSize]; ring
  rw [hnorm] at hsep
  have hbal : (B * δ + δ) * L = (k / 2) * L := by
    rw [show B * δ + δ = (B + 1) * δ by ring, hbalance]
  have hsum : (k / 2) * L ≤ (B + 1) * Real.log L + F := by
    dsimp [F]
    nlinarith only [hsep, hbl, hlogpen, hbal, le_abs_self (Real.log A - Real.log D)]
  have hquot : k / 2 ≤ (B + 1) * (Real.log L / L) + F * L⁻¹ := by
    rw [show (B + 1) * (Real.log L / L) + F * L⁻¹ = ((B + 1) * Real.log L + F) / L by ring]
    exact (le_div_iff₀ hL).mpr hsum
  by_contra! hlarge
  exact (not_lt_of_ge hquot) (hT L hlarge.le)

end Journal.Gaussian.Threshold
