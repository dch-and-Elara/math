import Network.FormatEncoderCones
import Network.FormatTruncation

namespace Network

open Set MeasureTheory
open scoped _root_.Topology ENNReal NNReal

variable {s d b : ℕ} {S : SideInfo s}

/-- Replacing sender and decoder on a high-mass compact set is a statement
    about the actual originally achieved MSE. It does not require the
    largest coordinate error of the original code to be small. -/
theorem format_replacement_mse {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (f g : IndexCode S d b ℝ ℝ)
    {L : NNReal} (hL : DecoderGains f L) (hf : Measurable f.send)
    (K : Set (Fin s → Block d)) (hK : MeasurableSet K) {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hsend : ∀ x ∈ K, dist (g.send x) (f.send x) ≤ a)
    (hdec : ∀ x ∈ K, ∀ i, dist (g.decode i (g.send x,fun j => x j))
      (f.decode i (g.send x,fun j => x j)) ≤ e)
    (hclip : ∀ i z k, g.decode i z k ∈ Icc (0:ℝ) 1) :
    formatIndexMSE S μ g ≤ 2 * formatIndexMSE S μ f + ENNReal.ofReal (2*(e+(L:ℝ)*a)^2) +
      (iidSource μ (fun _ : Fin s => d)) Kᶜ := by
  let ν := iidSource μ (fun _ : Fin s => d)
  let M := ∑ _ : Fin s, d
  let err (h : IndexCode S d b ℝ ℝ) (x : Fin s → Block d) (i : Fin s) (k : Fin d) : ℝ :=
    h.decode i (h.send x,fun j => x j) k - x i k
  let loss (h : IndexCode S d b ℝ ℝ) (x : Fin s → Block d) : ℝ≥0∞ :=
    (M:ℝ≥0∞)⁻¹ * ∑ i, ∑ k, ENNReal.ofReal ((err h x i k)^2)
  let E := ENNReal.ofReal (2*(e+(L:ℝ)*a)^2)
  have h₀ : 0 ≤ e+(L:ℝ)*a := add_nonneg he (mul_nonneg L.coe_nonneg ha)
  have hmeas : Measurable (loss f) := by
    apply measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_)
    have hm := (hL i).continuous.measurable.comp (hf.prodMk (Measurable.of_eval fun j : S i => measurable_pi_apply j.val))
    exact ((((measurable_pi_apply k).comp hm).sub
      ((measurable_pi_apply k).comp (measurable_pi_apply i))).pow_const 2).ennreal_ofReal
  have hnorm (c : ℝ≥0∞) : (M:ℝ≥0∞)⁻¹ * ((M:ℝ≥0∞)*c) ≤ c := by
    by_cases hm : M = 0
    · simp [hm]
    · rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hm) (ENNReal.natCast_ne_top M), one_mul]
  have hpoint : ∀ᵐ x ∂ν, loss g x ≤ 2*loss f x + E + Kᶜ.indicator 1 x := by
    filter_upwards [ae_supported_iid (d := fun _ : Fin s => d) measurableSet_Icc hμ] with x hx
    by_cases hxK : x ∈ K
    · have hclose (i : Fin s) (k : Fin d) : |err g x i k - err f x i k| ≤ e+(L:ℝ)*a := by
        let p := (g.send x,fun j : S i => x j)
        let q := (f.send x,fun j : S i => x j)
        have hpq : dist p q ≤ a := by
          rw [Prod.dist_eq]
          exact max_le (hsend x hxK) (by simpa only [p,q,dist_self] using ha)
        have hh := ((hL i).dist_le_mul p q).trans (mul_le_mul_of_nonneg_left hpq L.coe_nonneg)
        have htri := (dist_triangle (g.decode i p) (f.decode i p) (f.decode i q)).trans
          (add_le_add (hdec x hxK i) hh)
        have hk := (dist_le_pi_dist (g.decode i p) (f.decode i q) k).trans htri
        simpa only [err, p,q, Real.dist_eq, sub_sub_sub_cancel_right] using hk
      have hsq (i : Fin s) (k : Fin d) : ENNReal.ofReal ((err g x i k)^2) ≤
          2*ENNReal.ofReal ((err f x i k)^2) + E := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hh := pow_le_pow_left₀ (abs_nonneg _) (hclose i k) 2
        rw [sq_abs] at hh
        nlinarith only [hh, sq_nonneg (err g x i k - 2*err f x i k)]
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hsq i k
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul] at hsum
      have hM : M = s*d := by simp [M]
      rw [Set.indicator_of_notMem (show x ∉ Kᶜ from fun h => h hxK), add_zero]
      exact (mul_le_mul_right hsum _).trans (by
        rw [mul_add, hM]
        exact add_le_add (by simp [loss,hM,mul_left_comm])
          (by simpa only [hM, Nat.mul_comm d s] using hnorm E))
    · have hsq (i : Fin s) (k : Fin d) : ENNReal.ofReal ((err g x i k)^2) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hG := hclip i (g.send x,fun j => x j) k
        have hX := hx i k
        have hh : |err g x i k| ≤ 1 := abs_le.mpr ⟨by dsimp [err]; linarith [hG.1,hX.2],
          by dsimp [err]; linarith [hG.2,hX.1]⟩
        exact (sq_abs _).ge.trans (by simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2)
      have hsum : (∑ i, ∑ k, ENNReal.ofReal ((err g x i k)^2)) ≤ (M:ℝ≥0∞)*1 := by
        refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun k _ => hsq i k)).trans_eq ?_
        simp [M, nsmul_eq_mul, Nat.cast_mul]
      rw [Set.indicator_of_mem (show x ∈ Kᶜ from hxK), Pi.one_apply]
      exact ((mul_le_mul_right hsum _).trans (hnorm 1)).trans le_add_self
  calc
    _ ≤ ∫⁻ x, 2*loss f x + E + Kᶜ.indicator 1 x ∂ν := lintegral_mono_ae hpoint
    _ = _ := by
      have hI : Measurable (Kᶜ.indicator (1 : (Fin s → Block d) → ℝ≥0∞)) :=
        measurable_const.indicator hK.compl
      rw [lintegral_add_right _ hI, lintegral_indicator_one hK.compl,
        lintegral_add_right _ measurable_const, lintegral_const,
        measure_univ, mul_one, lintegral_const_mul _ hmeas]
      rfl

#print axioms Network.format_replacement_mse

end Network
