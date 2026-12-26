import QuantumCost.Reduction
import QuantumConclusion.Limit
import CostErrors.Bounds

namespace Journal.QuantumCost
open Journal.Annulus Journal.SectorGrid Journal.Coarse Journal.Comparison
open Journal.Gaussian Journal.Gaussian.Threshold Journal.SectorEffort Journal.Profitable
open Journal.FineCaps Journal.FineLoss Journal.LiftReadout Journal.ActiveBins Journal.FineWindows
open Journal.CapsReady Journal.ExactSteering Journal.QuantumWindows Journal.RateBridge
open Journal.QuantumConclusion Journal.CostErrors MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Topology ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

theorem weighted_near (hr : ReadoutEstimate) (d : ℕ) (σ : ℝ) (hσ : 1/2 < σ)
    (D : ℝ) (hD : 0 < D) (hgap : signalRadius σ * D < 2) (U : ℝ)
    (hbound : ExactBound.{0,0} d D U) : WeightedNearBound d σ U := by
  intro γ hγ ω hω hω' u hu δ hδ
  obtain ⟨ρ,hρ,ε₁,hε₁,ζ,hζ,hcaps⟩ := eventually_caps_ready d hσ hγ hD hgap hbound
  let κ := 10*((d:ℝ)+1)*ζ
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨η,_,_,b,hb,_,s,hs,N,hbase⟩ :=
    eventually_physical_reduction_fine_bins d hσ (sub_pos.mpr hω') (sub_lt_self 1 hω) hρ
  obtain ⟨e,he,ε₂,hε₂,k,_,hw⟩ := eventually_mode_windows d hσ hb hs (half_pos hζ)
  obtain ⟨a,ha,ha',hsmall⟩ := eventually_lossControl d hσ he.1 hω hω'.le hu
  obtain ⟨ε₃,hε₃,hl⟩ := hsmall ζ hζ
  let ε := min ε₁ (min ε₂ (ε₃/2))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂.1 (half_pos hε₃))
  have hεa : ε ≤ ε₁ := min_le_left _ _
  have hεb : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hεc : ε < ε₃ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self hε₃)
  have hε' := hεb.trans_lt hε₂.2
  let δ₀ := min a (δ/6)
  have hδ₀ : 0 < δ₀ := lt_min ha (by positivity)
  have hδa : δ₀ ≤ a := min_le_left _ _
  have hδ' : 5*δ₀ < δ := by linarith only [show δ₀ ≤ δ/6 from min_le_right _ _,hδ]
  have ht : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ h h' => ⟨h,h'⟩⟩
  have hfac := (likelihoodFactor_tendsto d hζ).eventually
    (le_mem_nhds (by linarith only [ha] : 1-a/2 < 1))
  filter_upwards [ht,rareMassScale_eventually_pos σ,
    hbase ζ hζ γ hγ ε hε hε' δ₀ hδ₀,hcaps s hs,hw,hl ε hε hεc,
    eventually_active_index_card_mul_le_one d hσ hζ, eventually_constants hk ha hδ' U u,
    eventually_cost_errors d hσ hγ hζ hδ₀, TotalEffort.eventually_total_effort_le d hσ hζ hγ hδ₀,
    hfac] with t ht hP hbase hcaps hw hl hrows hparam herr heff hfac
  intro n p hp
  have hR := (Journal.Localization.observationScale_parameters ht.1 ht.2).1
  obtain ⟨F,_,_,hI,_,hphys⟩ := hbase _ hp
  obtain ⟨m,hm,hm',⟨L⟩⟩ := hcaps η ε hε hεa n p hp F hI
  have hc : |(1-a)-1| ≤ a := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos ha]
  obtain ⟨Q⟩ := hl s ρ η κ U (1-a) hc n p F m L
  have hW := FineWindowBounds.of_windowBounds F hw hε hεb hR
  let B := (signalRadius σ + 2) * observationScale t
  have hB : 0 ≤ B := mul_nonneg (by linarith [signalRadius_gt_two hσ]) hR.le
  have hh := height_bound hW hR hε'
  have hpaid : PaidReadout F p κ B (ζ/2) e :=
    hr F p ht.1 ht.2 hp.moments hB hh hW
  have hbase' := hphys _ hW.union_measurable hW.central
  rw [sub_sub_cancel] at hbase'
  have heff' := heff s ρ η ε F n p hε hε' hI hp (fun i j => (compressedRow L i j).trace.re)
    (fun i j => (Complex.nonneg_iff.mp (compressedRow_posSemidef L ht.1 hP i j).trace_nonneg).1)
    L.trace_diff_nonneg L.weighted_trace_diff_le
  obtain ⟨hx,hz,hy⟩ := herr p.toNonSignaling hp
  have hcard := fine_index_card_mul_le_one F hζ ht.1 ht.2.le hI
  exact weighted_cost_at_scale Q hp ht.1 hP hω hω'.le ha ha'.le hδ₀.le hδa hparam.1 hfac
    hB hh (hrows s ρ η ε F) hW hpaid hbase' heff' hx (hy _ (Nat.cast_nonneg _) hcard)
    hz hparam.2

theorem quantum_bound (h : ReadoutEstimate) : QuantumBound :=
  quantum_bound_of_weighted_near (weighted_near h)

#print axioms weighted_near
#print axioms quantum_bound
end
end Journal.QuantumCost
