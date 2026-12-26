import TotalEffort.Finite
import ActiveBins.Physical
import Gaussian.PhysicalMass

namespace Journal.TotalEffort

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Coarse Journal.Comparison Journal.SectorEffort
  Journal.SectorGrid Journal.ActiveBins Journal.QuantumOrder Journal.RateBridge Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

variable {d : ℕ} {s ρ σ η ε t ζ : ℝ}

theorem omittedBinEvent_eq_preimage (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index) :
    omittedBinEvent F κ i = senderMark ⁻¹' omittedMark F κ i := by
  ext q
  simp only [omittedBinEvent, omittedMark, F.event_eq_preimage_mark, Set.mem_sdiff, binEvent_eq_preimage,
    mem_iUnion, mem_preimage, mem_inter_iff]
  exact ⟨fun ⟨hm, hj⟩ => ⟨hm, fun ⟨j, h⟩ => hj ⟨j, hm, h⟩⟩,
    fun ⟨hm, hj⟩ => ⟨hm, fun ⟨j, _, h⟩ => hj ⟨j, h⟩⟩⟩

private theorem sum_le_card_mul {ι : Type*} [Fintype ι] (f : ι → ℝ) {u : ℝ}
    (h : ∀ i, f i ≤ u) : (∑ i, f i) ≤ (Fintype.card ι : ℝ) * u := by
  calc
    _ ≤ ∑ _i : ι, u := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- Total effort reduction for the actual finite quantum policy, uniformly in the
physical fine sectors and the decrease from the original to the projected row traces. -/
theorem eventually_total_effort_le (d : ℕ) {σ ζ γ δ : ℝ}
    (hσ : 1 / 2 < σ) (hζ : 0 < ζ) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit,
      let κ := 10 * ((d : ℝ) + 1) * ζ
      let g := t ^ κ
      ∀ (s ρ η ε : ℝ) (F : FineSectors d s ρ σ η ε t ζ) (n : ℕ) (p : FiniteQuantumPolicy d n),
        0 < ε → ε < 1 / 8 →
        (Fintype.card F.Index : ℝ) ≤ t ^ (-(2 * ((d : ℝ) + 1) * ζ)) →
        NearGain σ γ t p.toNonSignaling →
        ∀ b : (i : F.Index) → ActiveIndex F κ i → ℝ,
          (∀ i j, 0 ≤ b i j) →
          (∀ i j, 0 ≤ (rowState p F κ i j).trace.re - b i j) →
          (∀ i j, binProbability F κ i j * ((rowState p F κ i j).trace.re - b i j) ≤
            rareMassScale σ t * g ^ 11) →
          t * (∑ i, effortOn σ p.toNonSignaling (F.event i)) ≤
            (∑ i, ∑ j, b i j * cellEffort σ t (F.center i) (activeSet F κ i j)) +
              δ * t * rareMassScale σ t := by
  let κ := 10 * ((d : ℝ) + 1) * ζ
  let a := 2 * ((d : ℝ) + 1) * ζ
  let u := κ - 2 * ζ - a
  let v := 11 * κ - 2 * ζ - a
  let C := effortConstant d σ
  let K := 5 * C ^ 2 + 2 * C
  have hC : 0 < C := effortConstant_pos d hσ
  have hK : 0 < K := by dsimp [K]; positivity
  have hu : 0 < u := by dsimp [u, κ, a]; nlinarith only [hζ, mul_nonneg (Nat.cast_nonneg d) hζ.le]
  have hv : 0 < v := by dsimp [v, κ, a]; nlinarith only [hζ, mul_nonneg (Nat.cast_nonneg d) hζ.le]
  have hδ₃ : 0 < δ / 3 := by positivity
  have ht : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht₁ => ⟨ht, ht₁⟩⟩
  have hu_lim := (rpow_mul_observationScale_pow_tendsto hu 2).const_mul (C ^ 2)
  have hv_lim := (rpow_mul_observationScale_pow_tendsto hv 2).const_mul (2 * C ^ 2)
  rw [mul_zero] at hu_lim hv_lim
  filter_upwards [ht, observationScale_tendsto.eventually (eventually_gt_atTop (1 : ℝ)),
    rareMassScale_eventually_pos σ, eventually_activeIndex_card_le d σ hσ hζ,
    eventually_omittedMark_actual_mass_le d σ κ hσ hζ,
    near_power_error d hσ hγ hζ 1 (div_pos hδ₃ hK),
    hu_lim.eventually (Iio_mem_nhds hδ₃), hv_lim.eventually (Iio_mem_nhds hδ₃)]
    with t ht hR hP hcount hom hnear hu_small hv_small
  change ∀ s ρ η ε (F : FineSectors d s ρ σ η ε t ζ) (n : ℕ) (p : FiniteQuantumPolicy d n), _
  intro s ρ η ε F n p _hε hε' hF hp b _hb hdrop hweighted
  let P := rareMassScale σ t
  let R := observationScale t
  let ν := actualLaw σ p.toNonSignaling
  let q := discardedProbability σ t p.toNonSignaling
  let D (i : F.Index) (j : ActiveIndex F κ i) :=
    binProbability F κ i j * ((rowState p F κ i j).trace.re - b i j)
  have hw : t ^ ζ ≤ R := (Real.rpow_le_one ht.1.le ht.2.le hζ.le).trans hR.le
  have hgeom : t * (K * R * t ^ ζ) * q ≤ (δ / 3) * t * P := by
    have h := hnear p.toNonSignaling hp
    simp only [pow_one] at h
    calc
      _ = (t * K) * (q * t ^ ζ * R) := by ring
      _ ≤ (t * K) * ((δ / 3 / K) * P) := mul_le_mul_of_nonneg_left h (mul_nonneg ht.1.le hK.le)
      _ = _ := by field_simp [hK.ne']
  have hom_sum : (∑ i, ν.real (omittedBinEvent F κ i)) ≤ P * t ^ u := by
    have hi (i : F.Index) : ν.real (omittedBinEvent F κ i) ≤ P * t ^ (κ - 2 * ζ) := by
      rw [omittedBinEvent_eq_preimage]
      exact hom s ρ η ε F i p.toNonSignaling hε'
    calc
      _ ≤ (Fintype.card F.Index : ℝ) * (P * t ^ (κ - 2 * ζ)) := sum_le_card_mul _ hi
      _ ≤ t ^ (-a) * (P * t ^ (κ - 2 * ζ)) := mul_le_mul_of_nonneg_right hF
        (mul_nonneg hP.le (Real.rpow_nonneg ht.1.le _))
      _ = P * t ^ u := by
        rw [mul_left_comm, ← Real.rpow_add ht.1, show -a + (κ - 2 * ζ) = u by dsimp [u]; ring]
  have hdrop_sum : (∑ i, ∑ j, D i j) ≤ P * t ^ v := by
    have hpow : 0 ≤ (t ^ κ) ^ (11 : ℕ) := pow_nonneg (Real.rpow_nonneg ht.1.le κ) 11
    have hi (i : F.Index) : (∑ j, D i j) ≤ t ^ (-(2 * ζ)) * (P * (t ^ κ) ^ 11) :=
      (sum_le_card_mul (D i) (hweighted i)).trans
        (mul_le_mul_of_nonneg_right (hcount s ρ η ε κ F i)
          (mul_nonneg hP.le hpow))
    calc
      _ ≤ (Fintype.card F.Index : ℝ) * (t ^ (-(2 * ζ)) * (P * (t ^ κ) ^ 11)) := sum_le_card_mul _ hi
      _ ≤ t ^ (-a) * (t ^ (-(2 * ζ)) * (P * (t ^ κ) ^ 11)) :=
        mul_le_mul_of_nonneg_right hF (mul_nonneg (Real.rpow_nonneg ht.1.le _)
          (mul_nonneg hP.le hpow))
      _ = P * t ^ v := by
        rw [← Real.rpow_mul_natCast ht.1.le κ 11]
        norm_num only [Nat.cast_ofNat]
        calc
          _ = P * ((t ^ (-a) * t ^ (-(2 * ζ))) * t ^ (κ * 11)) := by ring
          _ = _ := by
            rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1,
              show -a + -(2 * ζ) + κ * 11 = v by dsimp [v]; ring]
  have hom_error : t * (C ^ 2 * R ^ 2) * (∑ i, ν.real (omittedBinEvent F κ i)) ≤
      (δ / 3) * t * P := by
    have hsmall : C ^ 2 * (t ^ u * R ^ 2) < δ / 3 := hu_small
    calc
      _ ≤ t * (C ^ 2 * R ^ 2) * (P * t ^ u) :=
        mul_le_mul_of_nonneg_left hom_sum (mul_nonneg ht.1.le (mul_nonneg (sq_nonneg C) (sq_nonneg R)))
      _ = (C ^ 2 * (t ^ u * R ^ 2)) * (t * P) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hsmall.le (mul_nonneg ht.1.le hP.le)).trans_eq (by ring)
  have hdrop_error : t * (2 * C ^ 2 * R ^ 2) * (∑ i, ∑ j, D i j) ≤ (δ / 3) * t * P := by
    have hsmall : (2 * C ^ 2) * (t ^ v * R ^ 2) < δ / 3 := hv_small
    calc
      _ ≤ t * (2 * C ^ 2 * R ^ 2) * (P * t ^ v) := mul_le_mul_of_nonneg_left hdrop_sum
        (mul_nonneg ht.1.le (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C)) (sq_nonneg R)))
      _ = ((2 * C ^ 2) * (t ^ v * R ^ 2)) * (t * P) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hsmall.le (mul_nonneg ht.1.le hP.le)).trans_eq (by ring)
  have hfin := total_effort_le_finite p F κ hp.moments hσ hε' ht.1 hP hw b hdrop
  dsimp only [C, K, R, P, q, ν, D] at hgeom hom_error hdrop_error
  linarith only [hfin, hgeom, hom_error, hdrop_error]

end

end Journal.TotalEffort
