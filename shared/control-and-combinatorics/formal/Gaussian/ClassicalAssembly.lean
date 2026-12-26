import Gaussian.ModeConversion
import ModeGroups.Classical
import ModeDirections.Mass
import ModeDirections.Geometry
import ModeCharge.Sum
import ModeReplace.Actual
import ModeUpper.Uniform

namespace Journal.Gaussian
open MeasureTheory Set Filter Comparison Coarse Annulus ClassicalSets Concentration Replacement
  Window WindowSeparation ModeUpper ModeGroups ModeDirections ModeCharge ModeReplace
open scoped Topology ENNReal Function

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- Upper bound for all clipped deterministic policies with a positive
gain of the prescribed order. Parameters are chosen in the order needed
for separated windows before the strategy-dependent grouping. -/
theorem classical_near_upper (d : ℕ) {σ k γ : ℝ} (hs : 1/2 < σ)
    (hk : (sphericalCodeNumber d (signalRadius σ) : ℝ) < k) (hγ : 0 < γ) :
    ∀ᶠ t in cheapLimit, ∀ p : DeterministicPolicy d, NearGain σ γ t p.toNonSignaling →
      (affineValue d σ t).toReal - (policyCost σ t p.toNonSignaling).toReal ≤
        k * firstGainScale (gaussianScalarMaximum σ) σ t := by
  let M := sphericalCodeNumber d (signalRadius σ)
  have hψ := (gaussianScalarMaximum_spec hs).1
  obtain ⟨u,hu,δ,hδ,hslack⟩ := mode_slack (a := signalRadius σ) hψ (Nat.cast_nonneg _) hk
  obtain ⟨η,hη,_,ρ,hρ,_,hred⟩ := deterministic_reduction d hs
  obtain ⟨ε₁,hε₁,μ,hμ,hgroups⟩ := eventually_retained_mode_groups d hs hγ
  obtain ⟨ν,hν,hdir⟩ := mode_directions.{0} d hs hμ
  obtain ⟨w,hw,hwin⟩ := physical_windows d hs hν hρ
  obtain ⟨b,hb,hb₁,hmode⟩ := eventually_modeGain_le hs hw (by norm_num : (0:ℝ) < 1/8) hu d
  obtain ⟨ε₂,hε₂,hdirs⟩ := hdir b hb
  let ε := min (1/16) (min ε₁ ε₂)
  have he : 0 < ε := lt_min (by norm_num) (lt_min hε₁ hε₂)
  have he' : ε < 1/8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have he₁ : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have he₂ : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  let c := min b δ
  have hc : 0 < c := lt_min hb hδ
  have ht : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ h h' => ⟨h,h'⟩⟩
  filter_upwards [ht,hred γ hγ ε he he' c hc,hgroups η hη ε he he₁ δ hδ,
    hdirs ε he he₂,hwin,hmode,near_mode_masses.{0} d hs hγ hb,
    retained_effortGain_replace.{0} d (η := η) hs hγ he' hδ]
    with t ht hred hgroup hdir hwins hmode hmass hreplace
  intro p hp
  let S := retainedSource σ η ε t p
  let R := observationScale t
  let P := rareMassScale σ t
  have htp : 0 < t * P := by
    simpa only [firstGainScale,one_mul] using firstGainScale_pos (σ := σ) zero_lt_one ht.1 ht.2
  obtain ⟨n,hn,z,C,hC,hdis,hclose,hsep,hleft⟩ := hgroup p hp
  obtain ⟨I,fi,hcard,Z,U,hU,hd,hz,hs',hl⟩ :=
    nonempty_cover hn p S σ t μ δ z C (fun i => (hC i).1) hdis
      (iUnion_subset fun i => (hC i).2) hclose hsep hleft
  have hsub : ∀ i, U i ⊆ S := fun i => (hU i).2.2
  have hmeas : ∀ i, MeasurableSet (U i) := fun i => (hU i).1
  obtain ⟨H,e,he,hsep'⟩ := hdir p η I U Z (fun i => (hU i).2.1) hsub hz hs'
  obtain ⟨m,hm⟩ := hmass p hp η ε I U hsub
  let W := fun i => scaledWindow σ w R (e i)
  obtain ⟨hW,hdW,hunion,hann⟩ := hwins I e (fun i => (he i).1) hsep'
  have hbound : ∀ i, ∀ y ∈ W i, ‖y‖ ≤ (crossoverSlope σ+ρ)*R :=
    fun i y h => (hann (mem_iUnion.mpr ⟨i,h⟩)).2
  have hcost := hred p hp (⋃ i, W i) hunion hann
  have hfirst := hreplace p hp U Z hmeas hd hsub hl hz
  have hrare := sum_rareTrackingOn_toReal_le σ p hp.moments U W hmeas hd (iUnion_subset hsub)
  have hcen := sum_centralTrackingOn_toReal_eq p hp.bounded W hW hdW hbound
  have hsingle (i : I) :
      effortGain σ t (fun _ => Z i) (U i) - (rareTrackingOn σ p (U i) (W i)).toReal -
      (1-c)*(centralTrackingOn p (W i)).toReal ≤ u*(t*P) := by
    have hclose' : ∀ x ∈ U i, ‖p.sender x - H i • e i‖ ≤ t^(1/8:ℝ) := by
      intro x hx
      rw [← (he i).2.1,← dist_eq_norm]
      exact hz i x hx
    have hval := hmode p (e i) (U i) (H i) (m i) (he i).1 (hmeas i) (he i).2.2.2
      (hm i).2.2 (hm i).2.1.symm hclose'
    rw [(he i).2.1]
    exact real_mode_upper (min_le_left _ _) hb₁ (rareTrackingOn_ne_top σ p hp.moments (U i) (W i))
      (centralTrackingOn_ne_top p hp.bounded (hW i) (hbound i)) hval
  have hsize : (Fintype.card I : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
  have hfinal := sum_mode_upper (fun i => effortGain σ t (fun _ => Z i) (U i))
    (fun i => (rareTrackingOn σ p (U i) (W i)).toReal) (fun i => (centralTrackingOn p (W i)).toReal)
    hsize (hψ.trans hu) htp (show c ≤ δ from min_le_right _ _) hcost hfirst hrare hcen hsingle
  refine hfinal.trans ?_
  unfold firstGainScale
  exact (mul_le_mul_of_nonneg_right hslack.le htp.le).trans_eq (by unfold P; ring)

/-- Closed spherical codes govern the full unrestricted classical value. -/
theorem classicalFirstGain (d : ℕ) (_hd : 1 ≤ d) (σ : ℝ) (hs : 1/2 < σ) :
    ClassicalFirstGainTarget d σ := by
  apply classicalUpper_of_bounded hs
  apply bounded_of_near hs (by positivity)
  intro k hk γ hγ
  filter_upwards [classical_near_upper d hs hk hγ] with t ht
  rintro p ⟨q,rfl⟩ hp
  exact ht q hp

#print axioms classical_near_upper
#print axioms classicalFirstGain
end Journal.Gaussian
