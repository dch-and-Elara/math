import Gaussian.ScalarMajorant
import Achieve.ScalarPenalty

namespace Journal.Receiver
open Journal.Gaussian Gaussian.Threshold Gaussian.Achieve Filter MeasureTheory
open scoped Topology ENNReal

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

noncomputable def unitPenalty (σ m z : ℝ) :=
  crossoverConstant σ * Real.exp
    ((1 - crossoverPower σ) * Real.log Cell.receiverWeight +
      crossoverPower σ * Real.log (Cell.activationWeight * m) - crossoverPower σ * z)

theorem singlePenalty_tendsto {σ m : ℝ} (hs : 1/2 < σ) (hm : 0 < m) (z r : ℝ) (i : Label) :
    Tendsto (fun t => singlePenalty σ m z r t i / (t * rareMassScale σ t)) cheapLimit
      (𝓝 (unitPenalty σ m z)) := by
  letI : cheapLimit.IsCountablyGenerated := by unfold cheapLimit; infer_instance
  have hmass := assignedMass_limit hs hm i
  have h := normalizedOverlapPenalty_tendsto_of_scale hs Cell.receiverWeight_pos
    Cell.activationWeight_pos hm observationScale_tendsto hmass (extraVariance_vanishes σ) z
  have h1 := (offeredWidth_ratio hs z r).mul h
  have hlim : 1 * (crossoverConstant σ * Cell.receiverWeight ^ (1 - crossoverPower σ) *
      (Cell.activationWeight * m) ^ crossoverPower σ * Real.exp (-crossoverPower σ * z)) =
      unitPenalty σ m z := by
    rw [unitPenalty,one_mul,Real.rpow_def_of_pos Cell.receiverWeight_pos,
      Real.rpow_def_of_pos (mul_pos Cell.activationWeight_pos hm),
      mul_assoc (crossoverConstant σ),mul_assoc (crossoverConstant σ),
      ← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  rw [hlim] at h1
  apply h1.congr'
  have ha : 0 < signalRadius σ := lt_trans (by norm_num) (signalRadius_gt_two hs)
  have hh := (plateau_height_limit σ z).comp observationScale_tendsto
  have hh' : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ hp hl => ⟨hp,hl⟩⟩
  filter_upwards [hh', observationScale_tendsto.eventually (eventually_gt_atTop (0:ℝ)),
    hh.eventually (Ioi_mem_nhds ha)] with t ht hR hH
  have hheight : 0 < height σ (observationScale t) z := (div_pos_iff_of_pos_right hR).mp hH
  have hP : 0 < rareMassScale σ t := sourceMass_pos σ hR
  have hfun (x : ℝ) : overlapFactor (referenceLaw Cell.receiverWeight (extraVariance σ t) x)
      (activeLaw σ (observationScale t) Cell.activationWeight
        (assignedMass σ m t i / rareMassScale σ t) z x) = oneDimOverlap σ m z t i x := by
    unfold oneDimOverlap activeLaw referenceLaw scalarDensity outputScale
    rw [sourceMass_eq, mul_assoc Cell.activationWeight _ (rareMassScale σ t), div_mul_cancel₀ _ hP.ne',
      mul_assoc Cell.receiverWeight]
  simp only [normalizedOverlapPenalty,hfun,tariff_observationScale ht.1 ht.2.le,
    sourceMass_eq,singlePenalty]
  have htpos := ht.1
  field_simp

#print axioms singlePenalty_tendsto
end Journal.Receiver

