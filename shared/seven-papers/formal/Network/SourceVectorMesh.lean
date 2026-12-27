import Network.SourceVectorOuter
import Network.FormatConverseMesh
import Network.SourceGrid

namespace Network.Source
open Filter Set MeasureTheory
open scoped ENNReal NNReal _root_.Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : Set ℝ}

theorem compact_shift_entropy (hK : IsCompact K) (hμ : μ Kᶜ = 0) {h c : ℝ} (hh : 0 < h)
    {P : ℕ} (hP : ∀ x ∈ K, dist x c ≤ h*P) :
    gridEntropy μ h⁻¹ * Real.log 2 ≤ entropy μ (formatFiniteShift P c h) + Real.log 2 := by
  classical
  obtain ⟨I,g,hg,hval,hgrid⟩ := grid_model hK hμ (inv_pos.mpr hh)
  let Q := formatFiniteShift P c h
  have hQ := formatFiniteShift_measurable P c h
  have hc (u : Fin (2*P+1)) : ∃ J : Finset ↥I, (J.card:ℝ) ≤ 2 ∧
      ∀ x ∈ K, Q x = u → g x ∈ J := by
    by_cases H : ∃ x ∈ K, Q x = u
    · obtain ⟨x,hx,hxu⟩ := H
      let j := formatShiftedIndex c h x
      let v : ℤ := ⌊c/h+(j:ℝ)⌋
      let J := Finset.univ.filter (fun k : ↥I => k.val ∈ ({v,v+1} : Finset ℤ))
      refine ⟨J,Nat.cast_le.mpr ((Finset.card_le_card_of_injOn Subtype.val
        (fun _ hk => (Finset.mem_filter.mp hk).2) Subtype.val_injective.injOn).trans
        ((Finset.card_insert_le _ _).trans (by simp))),?_⟩
      intro y hy hyu
      have he := formatFiniteShift_injective_label P hh (hP y hy) (hP x hx) (hyu.trans hxu.symm)
      have hyl := (le_div_iff₀ hh).mp (Int.floor_le ((y-c)/h))
      have hyu' := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one ((y-c)/h))
      change ⌊(y-c)/h⌋ = j at he
      rw [he] at hyl hyu'
      have hl : c/h+(j:ℝ) ≤ h⁻¹*y := by
        rw [← mul_le_mul_iff_right₀ hh]; field_simp; linarith
      have hu : h⁻¹*y < c/h+(j:ℝ)+1 := by
        rw [← mul_lt_mul_iff_right₀ hh]; field_simp; linarith
      have hlo : v ≤ ⌊h⁻¹*y⌋ := Int.floor_mono hl
      have hhi : ⌊h⁻¹*y⌋ ≤ v+1 := by
        simpa [v,Int.floor_add_one] using Int.floor_mono hu.le
      have hv : ⌊h⁻¹*y⌋ = v ∨ ⌊h⁻¹*y⌋ = v+1 := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hval y hy]; simpa using hv⟩
    · exact ⟨∅,by simp,fun x hx h => (H ⟨x,hx,h⟩).elim⟩
  rw [hgrid,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  exact entropy_overlap (mem_ae_iff.mpr hμ : ∀ᵐ x ∂μ, x ∈ K) hg hQ (by norm_num) hc

variable {s : ℕ} {S : SideInfo s} {d A : Fin s → ℕ} {b : Fin (s+1) → ℕ}

set_option maxHeartbeats 1200000 in
theorem index_mesh_binary (hK : MeasurableSet K) (hμ : μ Kᶜ = 0)
    {R h η t c : ℝ} {P bw : ℕ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hh : 0 < h) (hη : 0 < η) (ht : 0 < t)
    {L : Fin (s+1) → NNReal} {f : Analog (indexDAG S) d b} (hL : Gains (indexDAG S) L f)
    (hgain : ∀ i : Fin s, (L i.succ : ℝ)*η ≤ t/2)
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) {B : ℝ} (hB : (runGain (indexDAG S) L 0 : ℝ)*R ≤ B)
    (hw : (2*⌈B/η⌉₊+1)^b 0 ≤ 2^bw)
    (hfit : ∀ i, A i = 0 ∨ (0 < d i ∧ 16*(2*P+1) ≤ d i ∧
      (A i : ℝ)*Real.log 2 ≤ d i*(entropy μ (formatFiniteShift P c h)-6-2*τ*Real.log ((2*P+1:ℕ)+1))))
    (hshare : ∀ i, A i ≠ 0 → σ*(∑ k, d k : ℕ) ≤ d i) :
    ∃ g : Discrete (indexDAG S) A (fun _ => bw) 2 2,
      ENNReal.ofReal (binaryBlockError (indexDAG S) g) ≤
        (ENNReal.ofReal (τ*σ))⁻¹ * (2^s*(μ {x | ¬FormatCellMargin c h t x} +
          (ENNReal.ofReal ((t/2)^2))⁻¹ * normalizedMSE (indexDAG S) μ f)) := by
  classical
  let G := indexDAG S
  let o : Block (b 0) := run G f 0 0
  let F := readIndex S f o
  let Q := formatFiniteShift P c h
  let X := iidSource μ d
  let κ := (ENNReal.ofReal ((t/2)^2))⁻¹
  let E := {x | ¬ FormatCellMargin c h t x}
  let W := 2*⌈B/η⌉₊+1
  let send (x : Source d) : Digits W (b 0) := formatWireLabel η B (F.send x)
  let read (i : Fin s) (p : Digits W (b 0) × (∀ j : S i, Block (d j))) :=
    wordLabel Q (F.read i (formatWireRead η B p.1,p.2))
  have hQ := formatFiniteShift_measurable P c h
  have hg := readIndex_gains S f o hL
  have hsend : Measurable send := (formatWireLabel_measurable η B).comp hg.1.continuous.measurable
  have hp : Measurable fun x : Source d => F.send x := hg.1.continuous.measurable
  have hreal (i : Fin s) : Measurable (fun x : Source d => F.read i (F.send x,fun j => x j)) :=
    (hg.2 i).continuous.measurable.comp (hp.prodMk (Measurable.of_eval fun j => measurable_pi_apply j.val))
  have hread (i : Fin s) : Measurable (fun x : Source d => read i (send x,fun j => x j)) :=
    (measurable_wordLabel hQ).comp ((hg.2 i).continuous.measurable.comp
      (((measurable_of_finite (formatWireRead (b := b 0) η B)).comp hsend).prodMk
        (Measurable.of_eval fun j => measurable_pi_apply j.val)))
  obtain ⟨g,hg'⟩ := variable_grid_to_binary (S := S) hK hμ hQ hτ hσ hfit hshare
    (by simpa only [digits_card] using hw) send read hread
  refine ⟨g,hg'.trans ?_⟩
  gcongr
  let v (i : Fin s) (j : Fin (d i)) (x : Source d) :=
    ENNReal.ofReal ((F.read i (F.send x, fun k => x k) j - x i j)^2)
  let loss (i : Fin s) (j : Fin (d i)) (x : Source d) :=
    if Q (x i j) = read i (send x,fun k => x k) j then (0:ℝ≥0∞) else 1
  have heval (i : Fin s) (j : Fin (d i)) : MeasurePreserving (fun x : Source d => x i j) X μ :=
    (measurePreserving_eval (fun _ : Fin (d i) => μ) j).comp
      (measurePreserving_eval (fun i : Fin s => Measure.pi fun _ : Fin (d i) => μ) i)
  have hv (i : Fin s) (j : Fin (d i)) : Measurable (v i j) :=
    ((((measurable_pi_apply j).comp (hreal i)).sub (heval i j).measurable).pow_const 2).ennreal_ofReal
  have hm (i : Fin s) (j : Fin (d i)) : Measurable (loss i j) :=
    (measurable_of_finite (fun p : Fin (2*P+1) × Fin (2*P+1) =>
      if p.1 = p.2 then (0:ℝ≥0∞) else 1)).comp
      ((hQ.comp (heval i j).measurable).prodMk ((measurable_pi_apply j).comp (hread i)))
  have hE : MeasurableSet E := (format_margin_measurable c h t).compl
  have hl (i : Fin s) (j : Fin (d i)) : (∫⁻ x, loss i j x ∂X) ≤ μ E + κ*∫⁻ x, v i j x ∂X := by
    let bad := (fun x : Source d => x i j) ⁻¹' E
    have hb : MeasurableSet bad := (heval i j).measurable hE
    calc
      _ ≤ ∫⁻ x, bad.indicator 1 x + κ*v i j x ∂X := by
        apply lintegral_mono_ae
        filter_upwards [ae_supported_iid (d := d) hK hμ] with x hx
        by_cases hxB : x ∈ bad
        · rw [indicator_of_mem hxB]; unfold loss; split <;> simp
        · rw [indicator_of_notMem hxB,zero_add]
          have hmargin : FormatCellMargin c h t (x i j) := not_not.mp hxB
          let a := F.read i (F.send x,fun k => x k) j
          by_cases ha : dist a (x i j) < t/2
          · have hnorm : dist x 0 ≤ R := by
              have hn : 0 ≤ R := (norm_nonneg _).trans (hR (x i j) (hx i j))
              exact (dist_pi_le_iff hn).mpr fun k => (dist_pi_le_iff hn).mpr fun l => by
                simpa only [Pi.zero_apply,dist_zero_right] using hR (x k l) (hx k l)
            have hsend0 : F.send 0 = 0 := sub_self o
            have hwire := (hg.1.dist_le_mul x 0).trans ((mul_le_mul_of_nonneg_left hnorm (by positivity)).trans hB)
            rw [hsend0,dist_zero_right] at hwire
            have hq := formatWire_dist hη (fun k => (norm_le_pi_norm (F.send x) k).trans hwire)
            have hrec := ((hg.2 i).dist_le_mul (formatWireRead η B (send x),fun k => x k)
              (F.send x,fun k => x k))
            rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hrec
            have hstep := ((dist_le_pi_dist _ _ j).trans
              (hrec.trans (mul_le_mul_of_nonneg_left hq (NNReal.coe_nonneg _)))).trans (hgain i)
            have hclose : |F.read i (formatWireRead η B (send x),fun k => x k) j - x i j| < t := by
              rw [← Real.dist_eq]; exact (dist_triangle _ a _).trans_lt (by linarith)
            have he := formatFiniteShift_of_eq P (format_round_stable hh hmargin hclose)
            have he' : Q (x i j) = read i (send x,fun k => x k) j := he.symm
            unfold loss
            rw [ite_eq_left he']
            exact zero_le
          · have hsq : (t/2)^2 ≤ (a-x i j)^2 := by
              rw [← sq_abs (a-x i j),← Real.dist_eq]
              exact pow_le_pow_left₀ (by positivity) (le_of_not_gt ha) 2
            have h1 : 1 ≤ κ*v i j x := by
              refine le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_le_ofReal hsq) κ)
              rw [ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]
            exact (by unfold loss; split <;> simp : loss i j x ≤ 1).trans h1
      _ = _ := by
        have hm' : Measurable (bad.indicator (1 : Source d → ℝ≥0∞)) := measurable_const.indicator hb
        rw [lintegral_add_left hm',lintegral_const_mul _ (hv i j),
          lintegral_indicator_one hb,(heval i j).measure_preimage hE.nullMeasurableSet]
  let D : ℝ≥0∞ := ↑(∑ i, d i)
  have sumIntegral (l : ∀ i, Fin (d i) → Source d → ℝ≥0∞) (hl : ∀ i j, Measurable (l i j)) :
      (∫⁻ x, D⁻¹ * ∑ i, ∑ j, l i j x ∂X) = D⁻¹*∑ i, ∑ j, ∫⁻ x, l i j x ∂X := by
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hl i j),
      lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hl i j)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ (fun j _ => hl i j)
  change (∫⁻ x, D⁻¹*∑ i, ∑ j, loss i j x ∂X) ≤ _
  rw [sumIntegral loss hm]
  have hM : normalizedMSE G μ f = D⁻¹*∑ i, ∑ j, ∫⁻ x, v i j x ∂X := by
    change (∫⁻ x, normalizedSquareError (indexDAG S) f x ∂X) = _
    simp_rw [indexLoss S f o]
    exact sumIntegral v hv
  rw [hM]
  calc
    _ ≤ D⁻¹*∑ i, ∑ j, (μ E+κ*∫⁻ x, v i j x ∂X) :=
      mul_le_mul_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hl i j) _
    _ = (D⁻¹*D)*μ E+κ*(D⁻¹*∑ i, ∑ j, ∫⁻ x, v i j x ∂X) := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← Finset.mul_sum,← Finset.sum_mul,← Nat.cast_sum,mul_add,D]
      ac_rfl
    _ ≤ _ := by
      apply add_le_add_left
      calc
        _ ≤ (1:ℝ≥0∞)*μ E := mul_le_mul' (ENNReal.inv_mul_le_one D) le_rfl
        _ = _ := one_mul _

#print axioms Network.Source.index_mesh_binary
end Network.Source
