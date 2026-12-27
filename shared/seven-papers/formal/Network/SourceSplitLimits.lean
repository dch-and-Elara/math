import Network.SourceSplitFinite
import Network.ChunkLimits

namespace Network.Source
open MeasureTheory Filter
open scoped ENNReal _root_.Topology

variable {s : ℕ} {S : SideInfo s} {A K : Set ℝ} {L : ℝ → Fin 2} {R γ δ : ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem splitRisk_limit (S : SideInfo s) (R : ℝ) (hδ : 0 < δ) :
    Tendsto (splitRisk S R δ) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ) * δ^2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have he := ((ht.const_div_atTop 1).const_mul 2).const_mul (s:ℝ)
  unfold splitRisk
  simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.Tendsto.const_mul
    (a := (Fintype.card (DemandGate (indexDAG S)) : ℝ≥0∞) * ENNReal.ofReal ((2*R)^2))
    (ENNReal.tendsto_ofReal he) (Or.inr (by finiteness))

theorem rounded_limit {N : ℕ → ℝ} {x y : ℕ → ℝ} {v : ℝ}
    (hN : ∀ j, 0 < N j) (ht : Tendsto N atTop atTop)
    (h : Tendsto (fun j => x j / N j) atTop (𝓝 v))
    (hround : ∀ j, |y j - x j| ≤ 1) : Tendsto (fun j => y j / N j) atTop (𝓝 v) := by
  have hh := scaled_slot_tendsto (x := x) (y := y) zero_lt_one zero_lt_one hN ht h
  simpa only [one_mul,div_one,inv_one] using hh (by simpa using hround)

theorem split_rate_limit {N : ℕ → ℝ} {b : ℕ → ℕ} {p c : ℝ}
    (hN : ∀ j, 0 < N j) (ht : Tendsto N atTop atTop)
    (hb : Tendsto (fun j => (b j : ℝ) / N j) atTop (𝓝 c)) (hp : 0 ≤ p) (hδ : 0 < δ) :
    Tendsto (fun j => normalized (indexDAG S) (fun _ => ⌊N j⌋₊)
      (fun _ => splitWidth s (b j) ⌊N j⌋₊ p δ) (N j)) atTop
      (𝓝 (ray S 1 (c + (s*(p+δ) + s*δ)))) := by
  let n := fun j => ⌊N j⌋₊
  have hn : Tendsto (fun j => (n j:ℝ) / N j) atTop (𝓝 1) := by
    apply rounded_limit (x := N) hN ht _ (fun j => Nat.abs_floor_sub_le (hN j).le)
    simp [div_self (hN _).ne']
  have hc (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun j => (⌈n j * z⌉₊:ℝ) / N j) atTop (𝓝 z) := by
    apply rounded_limit (x := fun j => n j * z) hN ht
    · simpa only [div_mul_eq_mul_div,one_mul] using hn.mul_const z
    · intro j
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.le_ceil _))]
      linarith [Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg (n j)) hz)]
  apply Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun _ => hn)
  refine tendsto_pi_nhds.mpr fun _ => ?_
  have he := hb.add (((hc (p+δ) (by positivity)).const_mul (s:ℝ)).add ((hc δ hδ.le).const_mul (s:ℝ)))
  simpa only [normalized,splitWidth,packedWidth,Nat.cast_add,Nat.cast_mul,add_div,
    mul_div_assoc,ray,n] using he

set_option maxHeartbeats 1200000 in
theorem split_limits (H : Split K A L γ) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hδ : 0 < δ) {z : Rate (indexDAG S)} (hz : z ∈ ExactLimits (indexDAG S) A)
    (ha : ∀ i, atomMass μ L 0 + δ < z.1 i) :
    ray S 1 (z.2 (castWire S) + (s*(atomMass μ L 1+δ) + s*δ)) ∈
      RobustLimits (indexDAG S) μ := by
  let G := indexDAG S
  obtain ⟨d,b,N,C,hN,ht,hg,hu⟩ := hz
  obtain ⟨R,hR,hr⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨t,ht'⟩ := exists_nat_gt (1/δ)
  have htδ := ((div_lt_iff₀ hδ).mp ht').le
  let W := max (max (2*R) 1) (max ((2:ℝ)^t) (∑ v, (C v:ℝ)))
  have hw : 2*R ≤ W := le_max_of_le_left (le_max_left _ _)
  have hw' : 1 ≤ W := le_max_of_le_left (le_max_right _ _)
  have hw'' : (2:ℝ)^t ≤ W := le_max_of_le_right (le_max_left _ _)
  have hc (v) : (C v:ℝ) ≤ W := le_max_of_le_right (le_max_of_le_right
    (Finset.single_le_sum (f := fun i => (C i:ℝ)) (fun i _ => (C i).coe_nonneg)
      (Finset.mem_univ v)))
  let n := fun j => ⌊N j⌋₊
  have hn : Tendsto n atTop atTop := tendsto_nat_floor_atTop.comp ht
  have hev : ∀ᶠ j in atTop, 0 < n j ∧
      ∀ i, (n j:ℝ) * (atomMass μ L 0 + δ) ≤ d j i := by
    apply (hn.eventually (eventually_gt_atTop 0)).and
    apply eventually_all.mpr
    intro i
    filter_upwards [(tendsto_pi_nhds.mp hu.fst_nhds i).eventually
      (lt_mem_nhds (ha i))] with j hj
    have hp := add_nonneg (atomMass_nonneg μ L 0) hδ.le
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (hN j).le) hp).trans
      ((lt_div_iff₀ (hN j)).mp hj).le
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 hev
  let φ := fun j => j+j₀
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono (fun j => Nat.le_add_right j j₀) tendsto_id
  let p := atomMass μ L 1
  let w := fun j => splitWidth s (b j 0) (n j) p δ
  let D : NNReal := ⟨W + W*W/γ,by have := H.pos; positivity⟩
  have hF (j) : ∃ F : Analog G (fun _ => n (φ j)) (fun _ => w (φ j)),
      Gains G (fun _ => D) F ∧ normalizedMSE G μ F ≤ splitRisk S R δ (n (φ j)) := by
    obtain ⟨g,he,hl⟩ := hg (φ j)
    obtain ⟨hn',hd⟩ := hj₀ (φ j) (Nat.le_add_left _ _)
    exact split_finite H hK hμ hR.le (by simpa only [Real.norm_eq_abs] using hr)
      hw hw' hw'' hδ htδ hn' hd he hl hc
  choose F hG hE using hF
  refine ⟨fun j _ => n (φ j),fun j _ => w (φ j),N ∘ φ,fun _ => D,F,
    fun j => hN _,ht.comp hφ,hG,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((splitRisk_limit S R hδ).comp (hn.comp hφ)) (fun _ => zero_le) hE
  · exact (split_rate_limit (S := S) (b := fun j => b j 0) hN ht
      (tendsto_pi_nhds.mp hu.snd_nhds (castWire S)) (atomMass_nonneg μ L 1) hδ).comp hφ

#print axioms Network.Source.split_limits
end Network.Source
