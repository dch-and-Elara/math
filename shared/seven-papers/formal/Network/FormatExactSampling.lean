import Network.FormatRMSRate

namespace Network

open Set MeasureTheory Filter
open scoped _root_.Topology NNReal

variable {s d b p : ℕ} {S : SideInfo s}

/-- Finitely many choices from positive-mass scalar neighborhoods can be
    made simultaneously so that every resulting raw grid point belongs
    to the original almost-sure success event. -/
theorem format_sample_exact_grid (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : Fin p → Set ℝ) (hp : ∀ j, μ (K j) ≠ 0)
    {Good : (Fin s → Block d) → Prop}
    (hG : ∀ᵐ x ∂iidSource μ (fun _ : Fin s => d), Good x) :
    ∃ r : Fin s → Fin d → Fin p → ℝ,
      (∀ i k j, r i k j ∈ K j) ∧ ∀ x : Fin s → Fin d → Fin p, Good (fun i k => r i k (x i k)) := by
  let ν := Measure.pi fun _ : Fin s => Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin p => μ
  let select (x : Fin s → Fin d → Fin p) (r : Fin s → Fin d → Fin p → ℝ) := fun i k => r i k (x i k)
  have hsel (x : Fin s → Fin d → Fin p) : MeasurePreserving (select x) ν (iidSource μ (fun _ => d)) := by
    have he (i : Fin s) : Measurable (fun (r : Fin d → Fin p → ℝ) k => r k (x i k)) :=
      Measurable.of_eval fun k => (measurable_pi_apply (x i k)).comp (measurable_pi_apply k)
    refine ⟨Measurable.of_eval (fun i => (he i).comp (measurable_pi_apply i)), ?_⟩
    rw [show select x = (fun r i => (fun (t : Fin d → Fin p → ℝ) k => t k (x i k)) (r i)) by rfl]
    change (Measure.pi _).map _ = _
    rw [Measure.pi_map_pi (fun i => (he i).aemeasurable)]
    unfold iidSource
    congr 1
    funext i
    rw [Measure.pi_map_pi (fun k => (measurable_pi_apply (x i k)).aemeasurable)]
    congr 1
    funext k
    rw [Measure.pi_map_eval]
    simp
  have hAll : ∀ᵐ r ∂ν, ∀ x, Good (select x r) :=
    ae_all_iff.mpr fun x => (hsel x).quasiMeasurePreserving.ae hG
  let R := univ.pi fun _ : Fin s => univ.pi fun _ : Fin d => univ.pi K
  have hR : ν R ≠ 0 := by
    simp only [ν, R, Measure.pi_pi, Finset.prod_ne_zero_iff]
    exact fun _ _ _ _ j _ => hp j
  obtain ⟨r, hr, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hR
    (ae_restrict_of_ae hAll)
  exact ⟨r,fun i k j => hr i (mem_univ i) k (mem_univ k) j (mem_univ j),hgood⟩

/-- Raw sides use the very same representatives as the sender. Quantizing
    the bounded broadcast therefore only consumes the wire part of the
    decoder's Lipschitz budget. -/
theorem format_quantize_exact_grid [NeZero p] (f : IndexCode S d b ℝ ℝ)
    {R η a : ℝ} {L : NNReal} (hR : EncoderBound f R) (hL : DecoderGains f L)
    (hη : 0 < η) (hgain : (L:ℝ)*η < a/2)
    (r : Fin s → Fin d → Fin p → ℝ) (hK : ∀ i k j, r i k j ∈ Icc (0:ℝ) 1)
    (hsep : ∀ i k j l, j ≠ l → a ≤ dist (r i k j) (r i k l))
    (hex : ∀ (x : Fin s → Fin d → Fin p) i, let y : Fin s → Block d := fun j k => r j k (x j k)
      f.decode i (f.send y, fun j => y j) = y i) :
    ∃ g : IndexCode S d b (Fin p) (Fin (2*⌈R/η⌉₊+1)), IndexExact univ g := by
  let encode (x : Fin s → Fin d → Fin p) : Fin s → Block d := fun j k => r j k (x j k)
  let g : IndexCode S d b (Fin p) (Fin (2*⌈R/η⌉₊+1)) :=
    ⟨fun x => formatWireLabel η R (f.send (encode x)), fun i z k => closestLabel (r i k) a
      (f.decode i (formatWireRead η R z.1, fun j k => r j k (z.2 j k)) k)⟩
  refine ⟨g, fun x _ i => ?_⟩
  let y := encode x
  let w := f.send y
  let w' := formatWireRead η R (formatWireLabel η R w)
  let z := fun j : S i => y j
  have hd := formatWire_dist hη (hR y (fun j k => hK j k (x j k)))
  have hg : dist (f.decode i (w',z)) (f.decode i (w,z)) ≤ (L:ℝ)*η :=
    ((hL i).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hd) L.coe_nonneg)
  funext k
  apply closestLabel_correct (r i k) (hsep i k)
  change dist (f.decode i (w',z) k) (r i k (x i k)) < a/2
  rw [show r i k (x i k) = f.decode i (w,z) k from (congrFun (hex x i) k).symm]
  exact ((dist_le_pi_dist _ _ k).trans hg).trans_lt hgain

#print axioms Network.format_sample_exact_grid
#print axioms Network.format_quantize_exact_grid

/-- Almost-sure exactness on any full-support interval law has the same
    binary infimum as the all-input model. -/
theorem format_ae_interval_converse (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hfull : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → μ (Ioo a b) ≠ 0)
    (f : IndexCode S d b ℝ ℝ) {R : ℝ} (hR : 0 ≤ R) (hbound : EncoderBound f R)
    {L : NNReal} (hL : DecoderGains f L)
    (hex : ∀ᵐ x ∂iidSource μ (fun _ : Fin s => d),
      ∀ i, f.decode i (f.send x, fun j => x j) = x i) :
    formatBinaryInf S * d ≤ b := by
  obtain ⟨C,hC⟩ := exists_nat_gt (8*R*((L:ℝ)+1)+3)
  let W (n : ℕ) := n+2*Nat.clog 2 (n+1)+Nat.clog 2 C
  have hfinite (n : ℕ) (hn : 0 < n) :
      (formatBinaryInf S * d) * n ≤ (b:ℝ) * (W n : ℝ) := by
    let p := (2:ℕ)^n
    have : NeZero p := ⟨pow_ne_zero _ (by decide)⟩
    let a := ((2:ℝ)^n)⁻¹
    let c (j : Fin p) := a * ((j.val:ℝ)+1/2)
    let K (j : Fin p) := Ioo (c j-a/8) (c j+a/8)
    have ha : 0 < a := by dsimp [a]; positivity
    have hap : a * (p:ℝ) = 1 := by dsimp [a,p]; push_cast; exact inv_mul_cancel₀ (by positivity)
    have hleft (j : Fin p) : 0 ≤ c j-a/8 := by
      dsimp [c]
      linarith only [mul_nonneg ha.le (Nat.cast_nonneg j.val), ha]
    have hright (j : Fin p) : c j+a/8 ≤ 1 := by
      have hj : (j.val:ℝ)+1 ≤ p := by exact_mod_cast j.isLt
      have ht := mul_le_mul_of_nonneg_left hj ha.le
      dsimp [c]
      linarith only [ht,hap,ha]
    obtain ⟨r, hr, hrExact⟩ := format_sample_exact_grid μ K
      (fun j => hfull _ _ (hleft j) (by linarith only [ha]) (hright j)) hex
    have hrK (i k j) : r i k j ∈ Icc (0:ℝ) 1 := ⟨(hleft j).trans (hr i k j).1.le,
      (hr i k j).2.le.trans (hright j)⟩
    have hsep (i k) (j l : Fin p) (hjl : j ≠ l) : a/2 ≤ dist (r i k j) (r i k l) := by
      have hs (j l : Fin p) (hlt : j < l) : a/2 ≤ r i k l - r i k j := by
        have hl : (j.val:ℝ)+1 ≤ l.val := by exact_mod_cast hlt
        have hh : c j + a ≤ c l := by
          have ht := mul_le_mul_of_nonneg_left hl ha.le
          dsimp [c]
          linarith only [ht]
        exact (show a/2 ≤ r i k l - r i k j by
          linarith only [hh, (hr i k j).2, (hr i k l).1, ha])
      rw [Real.dist_eq]
      rcases lt_or_gt_of_ne hjl with h | h
      · linarith only [hs j l h, neg_le_abs (r i k j-r i k l)]
      · exact (hs l j h).trans (le_abs_self _)
    have hη : 0 < formatConverseMesh n L := by unfold formatConverseMesh; positivity
    have hg : (L:ℝ)*formatConverseMesh n L < (a/2)/2 := by
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hh : 2 ≤ ((n:ℝ)+1)^2 := by nlinarith only [hn']
      have ht : a/(2*((n:ℝ)+1)^2) ≤ a/4 :=
        div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith only [hh])
      have hc : (L:ℝ)/(2*((L:ℝ)+1)) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith only [L.coe_nonneg])
      change (L:ℝ)*(a/(2*((n:ℝ)+1)^2)/(2*((L:ℝ)+1))) < (a/2)/2
      rw [← mul_div_assoc, mul_comm (L:ℝ), mul_div_assoc]
      exact (mul_lt_mul_of_pos_left hc (by positivity)).trans_le (by linarith only [ht])
    obtain ⟨g,hg⟩ := format_quantize_exact_grid f hbound hL hη hg r hrK hsep hrExact
    let m := 2*⌈R/formatConverseMesh n L⌉₊+1
    have : NeZero m := ⟨by dsimp [m]; omega⟩
    have hwire : m^b ≤ 2^(W n*b) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left ((Nat.le_pow_clog (by decide) m).trans
        (Nat.pow_le_pow_right (by decide) (format_mesh_wire_bound hR L hC.le n))) _
    obtain ⟨z,hz⟩ := index_recode (p' := 2) (q' := 2) g hg
      (show 2^(n*d) ≤ p^d by rw [pow_mul]) hwire
    by_cases hd : 0 < d
    · have h := formatBinaryInf_le z (Nat.mul_pos hn hd) hz
      push_cast at h
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h
    · have : d = 0 := by omega
      simpa only [this, Nat.cast_zero, mul_zero, zero_mul] using
        (mul_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg (W n)) : 0 ≤ (b:ℝ)*(W n:ℝ))
  have hratio : Tendsto (fun n : ℕ => (n:ℝ)/(n+1)) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [sub_zero] at ht
    apply ht.congr
    intro n
    have hp : (0:ℝ) < (n:ℝ)+1 := by positivity
    field_simp
    ring
  have hle : ∀ᶠ n : ℕ in atTop,
      (formatBinaryInf S*d)*((n:ℝ)/(n+1)) ≤ (b:ℝ)*((W n : ℝ)/(n+1)) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right (hfinite n hn) (by positivity : 0 ≤ (n:ℝ)+1)
  simpa only [mul_one] using le_of_tendsto_of_tendsto (hratio.const_mul (formatBinaryInf S*d))
    ((format_mesh_overhead_negligible C).const_mul (b:ℝ)) hle

#print axioms Network.format_ae_interval_converse

end Network
