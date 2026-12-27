import Network.OuterBooks
import Network.ChunkError

namespace Network.Source
open Set Filter MeasureTheory
open scoped ENNReal _root_.Topology

variable {s n : ℕ} (G : Topology s n)

/-- A bound on realized gain depends only on the graph and local gains. -/
noncomputable def runGain (L : Fin n → NNReal) (v : Fin n) : NNReal :=
  L v * (1 + ∑ w : G.incoming v, runGain L w.val)
termination_by v.val
decreasing_by exact G.earlier v w w.property

theorem run_gain {d : Fin s → ℕ} {b : Fin n → ℕ} {L : Fin n → NNReal}
    {f : Analog G d b} (hL : Gains G L f) (v : Fin n) :
    LipschitzWith (runGain G L v) (fun x => run G f x v) := by
  let C := runGain G L
  have hi (w : G.incoming v) := run_gain hL w.val
  let M : NNReal := 1 + ∑ w : G.incoming v, C w
  have hM : 1 ≤ M := by simp [M]
  have hC (w : G.incoming v) : C w ≤ M :=
    (Finset.single_le_sum (f := fun w : G.incoming v => C w) (fun _ _ => zero_le)
      (Finset.mem_univ w)).trans (by simp [M])
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [run_ports G f x,run_ports G f y,runGain,NNReal.coe_mul,mul_assoc]
  refine ((hL v).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (L v).coe_nonneg)
  apply ports_dist_le G (mul_nonneg M.coe_nonneg dist_nonneg)
  · exact le_mul_of_one_le_left dist_nonneg (by exact_mod_cast hM)
  · intro w
    exact ((hi w).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hC w) dist_nonneg)
termination_by v.val
decreasing_by exact G.earlier v w w.property

noncomputable def errorGain (L : Fin n → NNReal) : ℝ := 1 + ∑ v, (runGain G L v : ℝ)

variable {d : Fin s → ℕ} {b : Fin n → ℕ} {L : Fin n → NNReal} {f : Analog G d b}

theorem pointwise_error (hL : Gains G L f) {x y : Source d} {δ : ℝ}
    (hδ : 0 ≤ δ) (hxy : dist x y ≤ δ) : normalizedSquareError G f y ≤
      2 * normalizedSquareError G f x + 2*(Fintype.card (DemandGate G) : ℝ≥0∞)*
        ENNReal.ofReal ((errorGain G L*δ)^2) := by
  let N := ∑ i, d i
  let e := ENNReal.ofReal ((errorGain G L*δ)^2)
  have hc (v : Fin n) : (runGain G L v : ℝ) + 1 ≤ errorGain G L := by
    unfold errorGain
    linarith [Finset.single_le_sum (f := fun w : Fin n => (runGain G L w : ℝ))
      (fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ v)]
  have he (v : DemandGate G) (k : Fin (outputDim G d b v)) :
      ENNReal.ofReal ((run G f y v k - wanted G (demandGroup_spec G v) y k)^2) ≤
      2*ENNReal.ofReal ((run G f x v k - wanted G (demandGroup_spec G v) x k)^2)+2*e := by
    let h (z : Source d) := run G f z v k - wanted G (demandGroup_spec G v) z k
    have hp : dist (h y) (h x) ≤ errorGain G L*δ := by
      apply dist_sub_sub_le _ _ _ _ |>.trans
      have hrun := (dist_le_pi_dist _ _ k).trans ((run_gain G hL v).dist_le_mul y x)
      have hwan := (dist_le_pi_dist _ _ k).trans ((wanted_lipschitz G (demandGroup_spec G v)).dist_le_mul y x)
      rw [dist_comm y x] at hrun hwan
      have hlo := hrun.trans (mul_le_mul_of_nonneg_left hxy (NNReal.coe_nonneg _))
      have hhi : dist (wanted G (demandGroup_spec G v) y k) (wanted G (demandGroup_spec G v) x k) ≤ δ :=
        (by simpa using hwan.trans (mul_le_mul_of_nonneg_left hxy (by norm_num : (0:ℝ) ≤ ↑(1:NNReal))))
      exact (add_le_add hlo hhi).trans (by
        simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right (hc v) hδ)
    change ENNReal.ofReal (h y ^ 2) ≤ 2*ENNReal.ofReal (h x ^ 2)+2*e
    have hC : 0 ≤ errorGain G L*δ := mul_nonneg (by unfold errorGain; positivity) hδ
    have hh := pow_le_pow_left₀ dist_nonneg hp 2
    rw [Real.dist_eq,sq_abs] at hh
    have hh' : h y ^ 2 ≤ 2*h x ^ 2 + 2*(errorGain G L*δ)^2 := by
      nlinarith [sq_nonneg (h y-2*h x)]
    dsimp only [e]
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hh'
  have hb (v : DemandGate G) : outputDim G d b v ≤ N := by
    simp only [outputDim,demandGroup_spec G v,Option.elim_some]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  unfold normalizedSquareError
  change (N:ℝ≥0∞)⁻¹ * _ ≤ 2 * ((N:ℝ≥0∞)⁻¹ * _) + _
  calc
    _ ≤ (N:ℝ≥0∞)⁻¹ * (∑ v : DemandGate G, ∑ k, (2 * ENNReal.ofReal
        ((run G f x v k - wanted G (demandGroup_spec G v) x k)^2)+2*e)) := by
      exact mul_le_mul_right (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun k _ => he v k) _
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,mul_add,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      rw [mul_left_comm (N:ℝ≥0∞)⁻¹ 2]
      apply add_le_add_right
      calc
        _ ≤ (N:ℝ≥0∞)⁻¹ * (2*((Fintype.card (DemandGate G) : ℝ≥0∞) * ((N:ℝ≥0∞)*e))) := by
          apply mul_le_mul_right (mul_le_mul_right ?_ _) _
          calc
            _ ≤ ∑ _v : DemandGate G, (N:ℝ≥0∞)*e :=
              Finset.sum_le_sum fun v _ => mul_le_mul_left (by exact_mod_cast hb v) _
            _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        _ ≤ _ := by
          rw [show (N:ℝ≥0∞)⁻¹ * (2*(↑(Fintype.card (DemandGate G)) * (↑N * e))) =
            ((N:ℝ≥0∞)⁻¹*↑N)*(2*↑(Fintype.card (DemandGate G))*e) by ac_rfl]
          exact (mul_le_mul_left (ENNReal.inv_mul_le_one (N:ℝ≥0∞))
            (2*↑(Fintype.card (DemandGate G))*e)).trans_eq (one_mul _)

variable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
  {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Finite block transfer under a scalar coupling, with iid copies of the same
    coupling in every retained raw coordinate. -/
theorem coupled_mse {X Y : Ω → ℝ} (hx : MeasurePreserving X π μ) (hy : MeasurePreserving Y π ν)
    (hL : Gains G L f) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ ω, dist (X ω) (Y ω) ≤ δ) :
    normalizedMSE G ν f ≤ 2*normalizedMSE G μ f +
      2*(Fintype.card (DemandGate G) : ℝ≥0∞)*ENNReal.ofReal ((errorGain G L*δ)^2) := by
  let ρ := Measure.pi fun i : Fin s => Measure.pi fun _ : Fin (d i) => π
  have hx' := measurePreserving_pi (μ := fun i : Fin s => Measure.pi fun _ : Fin (d i) => π)
    (ν := fun i : Fin s => Measure.pi fun _ : Fin (d i) => μ)
    (fun i => measurePreserving_pi (fun _ : Fin (d i) => π) (fun _ => μ) (fun _ => hx))
  have hy' := measurePreserving_pi (μ := fun i : Fin s => Measure.pi fun _ : Fin (d i) => π)
    (ν := fun i : Fin s => Measure.pi fun _ : Fin (d i) => ν)
    (fun i => measurePreserving_pi (fun _ : Fin (d i) => π) (fun _ => ν) (fun _ => hy))
  have hm := measurable_normalizedSquareError G f hL
  unfold normalizedMSE iidSource
  rw [← hx'.map_eq,← hy'.map_eq,lintegral_map hm hy'.measurable,lintegral_map hm hx'.measurable]
  have hmX : Measurable (fun ω : (i : Fin s) → Fin (d i) → Ω =>
    normalizedSquareError G f (fun i k => X (ω i k))) := hm.comp hx'.measurable
  let B : ℝ≥0∞ := 2*(Fintype.card (DemandGate G) : ℝ≥0∞)*ENNReal.ofReal ((errorGain G L*δ)^2)
  have hB : (∫⁻ _ , B ∂ρ) = B := by simp [ρ]
  change _ ≤ _ + B
  rw [← lintegral_const_mul (μ := ρ) 2 hmX,← hB,← lintegral_add_right _ measurable_const]
  apply lintegral_mono
  intro ω
  exact pointwise_error G hL hδ ((dist_pi_le_iff hδ).mpr fun i =>
    (dist_pi_le_iff hδ).mpr fun k => h (ω i k))

#print axioms Network.Source.coupled_mse
end Network.Source
