import Threshold.Crossover
import Threshold.Escape

namespace Journal.Gaussian.Threshold

open Filter Set
open scoped Topology

theorem crossoverCenter_bound {σ W : ℝ} (hσ : 1 / 2 < σ) (hW : 0 ≤ W) (s z : ℝ) :
    |crossoverCenter σ s z| + W ≤ (1 + |Real.log (phi 0)| + W) * scalarSize s z := by
  have ha : 1 ≤ signalRadius σ := by linarith [signalRadius_gt_two hσ]
  have h₁ : |crossoverCenter σ s z| ≤ |z - (s + Real.log (phi 0))| := by
    unfold crossoverCenter
    rw [abs_div, abs_of_nonneg (show 0 ≤ signalRadius σ by linarith)]
    exact div_le_self (abs_nonneg _) ha
  have h₂ := (abs_sub z (s + Real.log (phi 0))).trans
    (add_le_add_right (abs_add_le s (Real.log (phi 0))) |z|)
  have hL := scalarSize_ge_one s z
  have hc : 0 ≤ |Real.log (phi 0)| + W := by positivity
  have hmul := mul_le_mul_of_nonneg_left hL hc
  unfold scalarSize at hmul ⊢
  nlinarith only [h₁.trans h₂, hmul]

noncomputable def remainderConstant (σ W : ℝ) : ℝ :=
  1 + |Real.log (phi 0)| + W + |signalRadius σ| + 1

noncomputable def remainderBound (σ W R s z : ℝ) : ℝ :=
  remainderConstant σ W ^ 2 * ((scalarSize s z / R) ^ 2 + (Real.log R / R) ^ 2)

theorem crossover_errors_le {σ W R : ℝ} (hσ : 1 / 2 < σ) (hW : 0 ≤ W) (hR : 0 < R)
    (s z : ℝ) {w : ℝ} (hw : w ∈ Icc (-W) W) :
    -remainderBound σ W R s z ≤ centralError σ R (crossoverCenter σ s z + w) ∧
    -remainderBound σ W R s z ≤ rareError R z (crossoverCenter σ s z + w) := by
  let d := crossoverCenter σ s z
  let L := scalarSize s z
  let D := 1 + |Real.log (phi 0)| + W
  let C := remainderConstant σ W
  let q := Real.log R
  have hL1 : 1 ≤ L := scalarSize_ge_one _ _
  have hL : 0 ≤ L := by linarith
  have hD : 1 ≤ D := by dsimp [D]; linarith [abs_nonneg (Real.log (phi 0))]
  have hC : 1 ≤ C := by dsimp [C, remainderConstant]; dsimp [D] at hD; linarith [abs_nonneg (signalRadius σ)]
  have hDC : D + 1 ≤ C := by dsimp [D, C, remainderConstant]; linarith [abs_nonneg (signalRadius σ)]
  have hAC : |signalRadius σ| ≤ C := by dsimp [D, C, remainderConstant] at *; linarith
  have hdz : |d| + W ≤ D * L := crossoverCenter_bound hσ hW s z
  have hsub : |d + w| ≤ D * L :=
    (abs_add_le d w).trans ((add_le_add_right ((abs_le.mpr hw)) |d|).trans hdz)
  have hz : |z| ≤ L := by dsimp [L, scalarSize]; linarith [abs_nonneg s]
  have hc : |signalRadius σ * q + (d + w)| ≤ C * L + C * |q| := by
    calc
      _ ≤ |signalRadius σ| * |q| + D * L := by rw [← abs_mul]; exact (abs_add_le ..).trans (add_le_add_right hsub _)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hAC (abs_nonneg q),
        mul_le_mul_of_nonneg_right (show D ≤ C by linarith) hL]
  have hr : |d + w - z - q| ≤ C * L + C * |q| := by
    calc
      _ ≤ D * L + L + |q| := (abs_sub ..).trans
        (add_le_add_left ((abs_sub ..).trans (add_le_add hsub hz)) _)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hDC hL,
        mul_le_mul_of_nonneg_right hC (abs_nonneg q)]
  have hsquare (u : ℝ) (hu : |u| ≤ C * L + C * |q|) :
      u ^ 2 ≤ 2 * C ^ 2 * (L ^ 2 + q ^ 2) := by
    have hCn : 0 ≤ C := by linarith
    have hn : 0 ≤ C * L + C * |q| := by positivity
    have habs : |u| ≤ abs (C * L + C * |q|) := by rwa [abs_of_nonneg hn]
    have h₁ := sq_le_sq.mpr habs
    have h₂ : 0 ≤ (C * L - C * |q|) ^ 2 := sq_nonneg _
    have h₃ : (C * |q|) ^ 2 = C ^ 2 * q ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith only [h₁, h₂, h₃]
  have hp : 0 < 2 * R ^ 2 := by positivity
  have hfactor : remainderBound σ W R s z * (2 * R ^ 2) = 2 * C ^ 2 * (L ^ 2 + q ^ 2) := by
    dsimp only [remainderBound, C, L, q]
    field_simp
  constructor
  · unfold centralError
    apply (le_div_iff₀ hp).mpr
    rw [neg_mul, hfactor]
    have h := hsquare _ hc
    nlinarith only [h, sq_nonneg (sourceLogShift σ * Real.log R)]
  · unfold rareError
    apply (le_div_iff₀ hp).mpr
    rw [neg_mul, hfactor]
    linarith only [hsquare _ hr]

theorem center_window_eventually {ι : Type*} {l : Filter ι} {R s z : ι → ℝ} {σ ε W : ℝ}
    (hσ : 1 / 2 < σ) (hε : 0 < ε) (hW : 0 ≤ W) (hR : Tendsto R l atTop)
    (hL : Tendsto (fun n => scalarSize (s n) (z n) / R n ^ 2) l (𝓝 0)) :
    ∀ᶠ n in l, |crossoverCenter σ (s n) (z n)| + W ≤ ε * R n ^ 2 := by
  let B := 1 + |Real.log (phi 0)| + W
  have hB : 0 < B := by dsimp [B]; linarith [abs_nonneg (Real.log (phi 0))]
  filter_upwards [hR.eventually (eventually_gt_atTop (0 : ℝ)),
    (tendsto_order.mp hL).2 (ε / B) (div_pos hε hB)] with n hn hh
  have hsize := (lt_div_iff₀ hB).mp hh
  have hp : 0 < R n ^ 2 := sq_pos_of_pos hn
  have hm : B * scalarSize (s n) (z n) ≤ ε * R n ^ 2 := by
    have hh' : (B * scalarSize (s n) (z n)) / R n ^ 2 < ε := by
      simpa only [mul_comm B, div_mul_eq_mul_div] using hsize
    exact ((div_lt_iff₀ hp).mp hh').le
  exact (crossoverCenter_bound hσ hW (s n) (z n)).trans hm

theorem remainderBound_le_linear_eventually {ι : Type*} {l : Filter ι} {R s z : ι → ℝ}
    (σ W : ℝ) (hR : Tendsto R l atTop)
    (hL : Tendsto (fun n => scalarSize (s n) (z n) / R n ^ 2) l (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, remainderBound σ W (R n) (s n) (z n) ≤ δ * scalarSize (s n) (z n) := by
  let C := remainderConstant σ W
  let q := fun n => (Real.log (R n) / R n) ^ 2
  have hq : Tendsto q l (𝓝 0) := by
    simpa only [q, Function.comp_def, zero_pow (by decide : (2 : ℕ) ≠ 0)] using (log_div_tendsto.comp hR).pow 2
  have ht : Tendsto (fun n => C ^ 2 * (scalarSize (s n) (z n) / R n ^ 2 + q n)) l (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hL.add hq).const_mul (C ^ 2)
  filter_upwards [(tendsto_order.mp ht).2 δ hδ] with n hn
  let L := scalarSize (s n) (z n)
  have hL1 : 1 ≤ L := scalarSize_ge_one _ _
  have hq0 : 0 ≤ q n := sq_nonneg _
  have hqL := mul_le_mul_of_nonneg_left hL1 hq0
  rw [mul_one] at hqL
  have h₂ := mul_le_mul_of_nonneg_right hn.le (show 0 ≤ L by linarith)
  calc
    _ = C ^ 2 * ((L / R n ^ 2) * L + q n) := by dsimp only [remainderBound, C, L, q]; rw [div_pow]; ring
    _ ≤ C ^ 2 * ((L / R n ^ 2) * L + q n * L) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hqL _) (sq_nonneg _)
    _ ≤ _ := by rw [← add_mul, ← mul_assoc]; exact h₂

end Journal.Gaussian.Threshold
