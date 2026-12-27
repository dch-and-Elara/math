import Network.OuterFiber
import Network.WindowQuantization

namespace Network

open MeasureTheory Finset
open scoped ENNReal

variable {s n l m d t : ℕ} {K : Set ℝ} (T : SeparatedPartitions K)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- All selected raw words are supported, use the same coarse word, and have
    separated fine words. The coarse context is built into the code. -/
def OuterBook (l m : ℕ) (e : Digits 2 t → Block d) : Prop :=
  (∀ u k, e u k ∈ K) ∧
  (∀ u v, wordLabel (T.label l) (e u) = wordLabel (T.label l) (e v)) ∧
  ∀ u v, u ≠ v → (d : ℝ) < ((T.size (l+m) : ℝ)+1) *
    misses (wordLabel (T.label (l+m)) (e u)) (wordLabel (T.label (l+m)) (e v))

def bookFits (μ : Measure ℝ) (l m d t : ℕ) : Prop :=
  t = 0 ∨ (16*T.branching^m ≤ d ∧
    (t : ℝ)*Real.log 2 ≤ d * (windowEntropy T μ l m * Real.log 2 - 7))

theorem select_group (hK : MeasurableSet K) (hμ : μ Kᶜ = 0) (hfit : bookFits T μ l m d t)
    (g : Block d → ℝ≥0∞) (hg : Measurable g) :
    ∃ e : Digits 2 t → Block d, OuterBook T l m e ∧
      ∀ u, g (e u) ≤ 2 * ∫⁻ z, g z ∂Measure.pi (fun _ : Fin d => μ) := by
  classical
  rcases hfit with rfl|⟨hd,ht⟩
  · let ν := Measure.pi (fun _ : Fin d => μ)
    have ha : ∀ᵐ z : Block d ∂ν, ∀ k, z k ∈ K := by
      have h : Set.pi Set.univ (fun _ : Fin d => K) ∈ ae ν := by
        rw [mem_ae_iff_prob_eq_one (MeasurableSet.univ_pi fun _ => hK)]
        simp [ν, Measure.pi_pi, (prob_compl_eq_zero_iff hK).mp hμ]
      exact Filter.Eventually.mono h fun _ hz k => hz k (Set.mem_univ _)
    have hex : ∃ z : Block d, (∀ k, z k ∈ K) ∧ g z ≤ 2 * ∫⁻ y, g y ∂ν := by
      by_contra! hn
      have hh : {z | g z ≤ 2 * ∫⁻ y, g y ∂ν} =ᵐ[ν] (∅ : Set (Block d)) := by
        filter_upwards [ha] with z hz
        simp [not_le.mpr (hn z hz)]
      have h := large_low_cost ν g hg
      rw [measureReal_congr hh, measureReal_empty] at h
      norm_num at h
    obtain ⟨z,hz,hc⟩ := hex
    exact ⟨fun _ => z,⟨fun _ => hz,fun _ _ => rfl,fun u v h => (h (Subsingleton.elim _ _)).elim⟩,
      fun _ => hc⟩
  · let L := T.label (l+m)
    let P := partitionAncestor T l m
    let p := atomMass μ L
    have hd' : 0 < d := lt_of_lt_of_le (Nat.mul_pos (by decide)
      (Nat.pow_pos T.branching_pos)) hd
    obtain ⟨S,hS,hinfo,hwit⟩ := many_good_words hK hμ (T.measurable_label (l+m)) P
      (partition_ancestor_branch_bound T l m) hd' hd g hg
    have he : windowEntropy T μ l m * Real.log 2 = shannon p - shannon (marginalMass p P) := by
      unfold p P L
      rw [ancestor_mass T hμ]
      simp only [windowEntropy,partitionEntropy,shannonBits,← sub_div,
        div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
    rw [he] at ht
    obtain ⟨y,hy⟩ := high_information_fiber p (atomMass_nonneg _ _) (atomMass_sum μ
      (T.measurable_label (l+m))) P S hS hinfo hd' ht
    obtain ⟨w,hw,hsep⟩ := outer_packing _ hy
    choose e hK' hcost heq using fun u => hwit (w u) (mem_filter.mp (hw u)).1
    have hparent (u : Digits 2 t) : wordLabel (T.label l) (e u) = y := by
      have he' : P ∘ w u = y := (mem_filter.mp (hw u)).2
      rw [← he', ← heq u]
      exact funext fun k => (partition_ancestor_on_support T l m (hK' u k)).symm
    refine ⟨e,⟨hK',fun u v => (hparent u).trans (hparent v).symm,fun u v h => ?_⟩,hcost⟩
    rw [heq u,heq v]
    exact hsep u v h

variable (G : Topology s n) {D A : Fin s → ℕ} {b : Fin n → ℕ}

theorem measurable_normalizedSquareError (F : Analog G D b) {L : Fin n → NNReal}
    (hL : Gains G L F) : Measurable (normalizedSquareError G F) := by
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro v _
  apply Finset.measurable_sum
  intro k _
  obtain ⟨_,hv⟩ := realized_lipschitz G F hL v
  have h := (measurable_pi_apply k).comp hv.continuous.measurable
  exact ((h.sub ((measurable_pi_apply k).comp
    (wantedLinear G (d := D) (b := b) (demandGroup_spec G v)).continuous.measurable)).pow_const
      2).ennreal_ofReal

theorem select_outer_books (hK : MeasurableSet K) (hμ : μ Kᶜ = 0)
    (F : Analog G D b) {L : Fin n → NNReal} (hL : Gains G L F)
    (hfit : ∀ i, bookFits T μ l m (D i) (A i)) :
    ∃ E : ∀ i, Digits 2 (A i) → Block (D i), (∀ i, OuterBook T l m (E i)) ∧
      (∑ y : BinarySources A, normalizedSquareError G F (fun i => E i (y i))) ≤
        (Fintype.card (BinarySources A) : ℝ≥0∞) * 2^s * normalizedMSE G μ F :=
  product_selection (Y := fun i => Digits 2 (A i)) (X := fun i => Block (D i))
    (fun i => Measure.pi (fun _ : Fin (D i) => μ)) (fun _ => OuterBook T l m)
    (fun i => select_group T hK hμ (hfit i)) _ (measurable_normalizedSquareError G F hL)

noncomputable def outerRead {a : ℕ} (w : Digits 2 t → (Fin d → Fin a)) (z : Fin d → Fin a) :
    Digits 2 t := by
  classical
  exact if h : ∃ u, 2*((a : ℝ)+1)*misses z (w u) ≤ d then Classical.choose h else 0

theorem outerRead_miss {e : Digits 2 t → Block d} (he : OuterBook T l m e)
    (z : Fin d → Fin (T.size (l+m))) (u : Digits 2 t)
    (hbad : outerRead (fun v => wordLabel (T.label (l+m)) (e v)) z ≠ u) :
    (d : ℝ) < 2*((T.size (l+m) : ℝ)+1)*misses z (wordLabel (T.label (l+m)) (e u)) := by
  let w (v : Digits 2 t) := wordLabel (T.label (l+m)) (e v)
  let C := (T.size (l+m) : ℝ) + 1
  by_contra! h
  have hex : ∃ v, 2*C*misses z (w v) ≤ d := ⟨u,h⟩
  change outerRead w z ≠ u at hbad
  rw [outerRead, dite_eq_left hex] at hbad
  have hsep : (d : ℝ) < C * misses (w (Classical.choose hex)) (w u) :=
    he.2.2 _ _ hbad
  have htri := misses_triangle (w (Classical.choose hex)) z (w u)
  rw [misses_comm _ z] at htri
  change 2*C*misses z (w u) ≤ d at h
  have hct := mul_le_mul_of_nonneg_left htri (by dsimp [C]; positivity : 0 ≤ C)
  linarith only [h,Classical.choose_spec hex,hsep,hct]

#print axioms Network.select_outer_books
#print axioms Network.outerRead_miss

end Network
