import Network.SourceIndexFamily
import Network.FormatOuterBook
import Network.WindowLower

namespace Network.Source
open Set Filter Finset MeasureTheory
open scoped ENNReal

variable {s a : ℕ} {K : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

def GridBook (Q : ℝ → Fin a) (K : Set ℝ) (τ : ℝ) {d t : ℕ} (e : Digits 2 t → Block d) : Prop :=
  (∀ u k, e u k ∈ K) ∧ ∀ u v, u ≠ v → (2*τ)*d < misses (wordLabel Q (e u)) (wordLabel Q (e v))

theorem select_grid_book (hK : MeasurableSet K) (hμ : μ Kᶜ = 0) {Q : ℝ → Fin a} (hQ : Measurable Q)
    {τ : ℝ} (hτ : 0 < τ) {d t : ℕ}
    (hfit : t = 0 ∨ (0 < d ∧ 16*a ≤ d ∧ t*Real.log 2 ≤ d*(shannon (atomMass μ Q)-6-2*τ*Real.log (a+1))))
    (g : Block d → ℝ≥0∞) (hg : Measurable g) :
    ∃ e : Digits 2 t → Block d, GridBook Q K τ e ∧
      ∀ u, g (e u) ≤ 2*∫⁻ z, g z ∂Measure.pi (fun _ : Fin d => μ) := by
  classical
  rcases hfit with rfl | ⟨hd,hD,ht⟩
  · let ν := Measure.pi (fun _ : Fin d => μ)
    have hae : ∀ᵐ z : Block d ∂ν, ∀ k, z k ∈ K :=
      ae_all_iff.mpr fun k => (measurePreserving_eval (fun _ : Fin d => μ) k).quasiMeasurePreserving.ae
        (mem_ae_iff.mpr hμ)
    have hex : ∃ z : Block d, (∀ k, z k ∈ K) ∧ g z ≤ 2 * ∫⁻ y, g y ∂ν := by
      by_contra! hn
      have hh : {z | g z ≤ 2 * ∫⁻ y, g y ∂ν} =ᵐ[ν] (∅ : Set (Block d)) := by
        filter_upwards [hae] with z hz
        simp [not_le.mpr (hn z hz)]
      have h := large_low_cost ν g hg
      rw [measureReal_congr hh,measureReal_empty] at h
      norm_num at h
    obtain ⟨z,hz,hcost⟩ := hex
    exact ⟨fun _ => z,⟨fun _ => hz,fun u v h => (h (Subsingleton.elim _ _)).elim⟩,fun _ => hcost⟩
  · obtain ⟨e,hK',hsep,hcost⟩ := format_choose_outer_book hK hμ Q hQ hd hD
      (show 0 ≤ 2*τ by positivity) ht g hg
    exact ⟨e,⟨hK',hsep⟩,hcost⟩

private noncomputable def hammingRead {d t : ℕ} (w : Digits 2 t → Digits a d) (τ : ℝ)
    (z : Digits a d) : Digits 2 t := by
  classical
  exact if h : ∃ u, misses (w u) z ≤ τ*d then h.choose else 0

private theorem hammingRead_eq {d t : ℕ} (w : Digits 2 t → Digits a d) {τ : ℝ}
    (hw : ∀ u v, u ≠ v → (2*τ)*d < misses (w u) (w v)) {u : Digits 2 t} {z : Digits a d}
    (hu : misses (w u) z ≤ τ*d) : hammingRead w τ z = u := by
  let h : ∃ u, misses (w u) z ≤ τ*d := ⟨u,hu⟩
  unfold hammingRead
  rw [dite_eq_left h]
  by_contra hn
  have hh := hw h.choose u hn
  have htri := misses_triangle (w h.choose) z (w u)
  rw [misses_comm z (w u)] at htri
  linarith [h.choose_spec]

variable {S : SideInfo s} {d A : Fin s → ℕ} {W : Type} [Fintype W]

noncomputable def gridLoss (Q : ℝ → Fin a) (send : Source d → W)
    (read : ∀ i, W × (∀ j : S i, Block (d j)) → Digits a (d i)) (x : Source d) : ℝ≥0∞ :=
  (↑(∑ i, d i) : ℝ≥0∞)⁻¹ *
    ∑ i, ∑ j : Fin (d i), if wordLabel Q (x i) j = read i (send x,fun v => x v) j then 0 else 1

omit [Fintype W] in
theorem measurable_gridLoss {Q : ℝ → Fin a} (hQ : Measurable Q) (send : Source d → W)
    (read : ∀ i, W × (∀ j : S i, Block (d j)) → Digits a (d i))
    (hm : ∀ i, Measurable (fun x : Source d => read i (send x,fun v => x v))) :
    Measurable (gridLoss Q send read) := by
  classical
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact (measurable_of_finite (fun z : Fin a × Fin a => if z.1 = z.2 then (0:ℝ≥0∞) else 1)).comp
    ((((hQ.comp (measurable_pi_apply j)).comp (measurable_pi_apply i))).prodMk
      ((measurable_pi_apply j).comp (hm i)))

set_option maxHeartbeats 1000000 in
theorem variable_grid_to_binary (hK : MeasurableSet K) (hμ : μ Kᶜ = 0)
    {Q : ℝ → Fin a} (hQ : Measurable Q) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hfit : ∀ i, A i = 0 ∨ (0 < d i ∧ 16*a ≤ d i ∧
      (A i : ℝ)*Real.log 2 ≤ d i*(shannon (atomMass μ Q)-6-2*τ*Real.log (a+1))))
    (hshare : ∀ i, A i ≠ 0 → σ*(∑ k, d k : ℕ) ≤ d i)
    {bw : ℕ} (hw : Fintype.card W ≤ 2^bw) (send : Source d → W)
    (read : ∀ i, W × (∀ j : S i, Block (d j)) → Digits a (d i))
    (hm : ∀ i, Measurable (fun x : Source d => read i (send x,fun v => x v))) :
    ∃ f : Discrete (indexDAG S) A (fun _ => bw) 2 2,
      ENNReal.ofReal (binaryBlockError (indexDAG S) f) ≤
        (ENNReal.ofReal (τ*σ))⁻¹ * (2^s*∫⁻ x, gridLoss Q send read x ∂iidSource μ d) := by
  classical
  let G := indexDAG S
  let cost := gridLoss Q send read
  let _ : Nonempty W := ⟨send 0⟩
  obtain ⟨E,hE,hcost⟩ := product_selection (X := fun i => Block (d i)) (Y := fun i => Digits 2 (A i))
    (fun i => Measure.pi (fun _ : Fin (d i) => μ)) (fun _ => GridBook Q K τ)
    (fun i => select_grid_book hK hμ hQ hτ (hfit i)) cost (measurable_gridLoss hQ send read hm)
  obtain ⟨pack⟩ : Nonempty (W ↪ Digits 2 bw) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [digits_card] using hw)
  let raw (x : BinarySources A) : Source d := fun i => E i (x i)
  let F : IndexFamily S (fun i => Digits 2 (A i)) (Digits 2 bw) :=
    ⟨fun x => pack (send (raw x)),fun i p => hammingRead (fun u => wordLabel Q (E i u)) τ
      (read i (Function.invFun pack p.1, fun j => E j (p.2 j)))⟩
  let e₀ := wireLabels G (d := A) (b := fun _ => bw) (p := 2) (q := 2) (v := 0) rfl
  let e (i : Fin s) := demandLabels G (d := A) (b := fun _ => bw) (p := 2) (q := 2) (index_demand S i)
  let f : Discrete G A (fun _ => bw) 2 2 := F.diagram S e₀ e
  refine ⟨f,?_⟩
  have hb (x : BinarySources A) (hx : ¬ BinarySuccess G f x) :
      ENNReal.ofReal (τ*σ) ≤ 1 * cost (raw x) := by
    simp only [one_mul]
    have h : ∃ i, F.read i (F.send x, fun j => x j) ≠ x i := by
      by_contra! h
      apply hx
      intro v
      obtain ⟨i,rfl⟩ := (indexDemands S).symm.surjective v
      change run G f x i.succ = discreteWanted G (index_demand S i) x
      apply (e i).injective
      rw [F.diagram_read S,show e i (discreteWanted G (index_demand S i) x) = x i from
        demandLabels_wanted G (index_demand S i) x]
      exact h i
    obtain ⟨i,hi⟩ := h
    have ha : A i ≠ 0 := by
      intro he
      have : Subsingleton (Digits 2 (A i)) := by rw [he]; infer_instance
      exact hi (Subsingleton.elim _ _)
    let z := read i (send (raw x),fun j => raw x j)
    have he : τ*d i < misses (wordLabel Q (E i (x i))) z := by
      by_contra! hh
      apply hi
      change hammingRead _ τ (read i (Function.invFun pack (pack (send (raw x))),_)) = _
      rw [Function.leftInverse_invFun pack.injective]
      exact hammingRead_eq _ (hE i).2 hh
    let D := ∑ j, d j
    have hD : (0:ℝ≥0∞) < D := by
      have hd : 0 < d i := ((hfit i).resolve_left ha).1
      exact_mod_cast hd.trans_le (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i))
    have hbound : ENNReal.ofReal (τ*σ) * (D:ℝ≥0∞) ≤ ∑ j, ∑ k : Fin (d j),
        if wordLabel Q (raw x j) k = read j (send (raw x),fun v => raw x v) k then (0:ℝ≥0∞) else 1 := by
      have hle := (mul_le_mul_of_nonneg_left (hshare i ha) hτ.le).trans he.le
      have hp := ENNReal.ofReal_le_ofReal hle
      rw [← mul_assoc,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
        show misses (wordLabel Q (E i (x i))) z = ∑ k : Fin (d i),
          if wordLabel Q (raw x i) k = z k then (0:ℝ) else 1 from rfl,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split <;> norm_num)] at hp
      simp only [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero,ENNReal.ofReal_one] at hp
      exact hp.trans (Finset.single_le_sum (f := fun j => ∑ k : Fin (d j),
        if wordLabel Q (raw x j) k = read j (send (raw x),fun v => raw x v) k then (0:ℝ≥0∞) else 1)
        (fun _ _ => zero_le) (mem_univ i))
    unfold cost gridLoss
    have h := mul_le_mul_right hbound (D:ℝ≥0∞)⁻¹
    calc
      _ = (D:ℝ≥0∞)⁻¹*(ENNReal.ofReal (τ*σ)*(D:ℝ≥0∞)) := by
        rw [mul_left_comm,ENNReal.inv_mul_cancel hD.ne' (by finiteness),mul_one]
      _ ≤ _ := h
  have hsum : (∑ x, cost (raw x)) ≤ (Fintype.card (BinarySources A) : ℝ≥0∞) *
      (2^s*∫⁻ x, cost x ∂iidSource μ d) := by
    rw [← mul_assoc]
    exact hcost
  simpa only [one_mul] using blockError_from_sum G f (fun x => cost (raw x))
    (mul_pos hτ hσ) hb hsum

#print axioms Network.Source.variable_grid_to_binary
end Network.Source
