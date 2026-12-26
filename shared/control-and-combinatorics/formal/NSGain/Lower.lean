import NSGain.Assembly
import NSTracking.Tracking
import NSMiss.Miss

namespace Journal.NSGain

open Gaussian Filter
open scoped Topology

/-- Section 3: the normalized gain of the actual nonsignaling value is at
least the reciprocal of the maximal unit-ball cap fraction. -/
theorem nonsignaling_gain_lower (d : ℕ) (hd : 2 ≤ d) {σ : ℝ} (hs : 1 / 2 < σ) :
    GainLower cheapLimit (nonsignalingGain d σ)
      (1 / CapPacking.f_d d hd (signalRadius σ)) := by
  intro k hk
  let ε := (1 / CapPacking.f_d d hd (signalRadius σ) - k) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hk)
  obtain ⟨n, e, w, hi, he, _, hpack, hweight⟩ := exists_fractional_weights d hd hs hε
  have hk' : k < ∑ i, w.mass i := by
    have h : k < 1 / CapPacking.f_d d hd (signalRadius σ) - ε := by
      dsimp [ε]
      linarith
    exact h.trans_le hweight
  obtain ⟨_, m, hm, z, hopt⟩ := gaussianScalarMaximum_spec hs
  let r := signalRadius σ / 2
  have hr : 1 < r := by dsimp [r]; linarith [signalRadius_gt_two hs]
  exact fixed_packing_gain_lower w e he hi hs hm z r hopt
    (witness_tracking_le w e he σ m z r)
    (missPenalty_limit w e he hi hs hm hr hpack z) k hk'

theorem nonsignaling_gain_liminf (d : ℕ) (hd : 2 ≤ d) {σ : ℝ} (hs : 1 / 2 < σ) :
    ((1 / CapPacking.f_d d hd (signalRadius σ) : ℝ) : EReal) ≤
      Filter.liminf (fun t => (nonsignalingGain d σ t : EReal)) cheapLimit := by
  by_contra! h
  obtain ⟨k, hkl, hk⟩ := EReal.exists_between_coe_real h
  have hev : ∀ᶠ t in cheapLimit, (k : EReal) ≤ (nonsignalingGain d σ t : EReal) :=
    (nonsignaling_gain_lower d hd hs k (EReal.coe_lt_coe_iff.mp hk)).mono
      fun _ ht => (EReal.coe_lt_coe ht).le
  exact hkl.not_ge (Filter.le_liminf_of_le (h := hev))

#print axioms nonsignaling_gain_lower
#print axioms nonsignaling_gain_liminf

end Journal.NSGain
