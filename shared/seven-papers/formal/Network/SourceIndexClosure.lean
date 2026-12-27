import Network.SourceIndexFamily
import Network.SourceInformation
import Network.FormatIndex

namespace Network.Source
open Finset Filter Set
open scoped _root_.Topology

variable {s : ℕ} {S : SideInfo s} {d : Fin s → ℕ} {b : Fin (s+1) → ℕ}

/-- Translate the full binary message vector at the shared encoder. The header
    specifies a translate on which all demands succeed at once. -/
theorem index_error_remove (f : Discrete (indexDAG S) d b 2 2)
    (hf : binaryBlockError (indexDAG S) f ≤ 1/2) :
    ∃ g : Discrete (indexDAG S) d (fun _ => Nat.clog 2 ((∑ i, d i)+1) + b 0) 2 2,
      ZeroError (indexDAG S) g := by
  classical
  let G := indexDAG S
  let X := BinarySources d
  let r := ∑ i, d i
  let Bad := (Finset.univ : Finset X).filter fun x => ¬BinarySuccess G f x
  have hc : Fintype.card X = 2^r := by
    rw [Fintype.card_pi]; simp only [digits_card,Finset.prod_pow_eq_pow_sum,r]
  have hB : 2*Bad.card ≤ Fintype.card X := by
    have hN : 0 < (Fintype.card X : ℝ) := by rw [hc]; positivity
    have he : (Bad.card : ℝ) / Fintype.card X ≤ 1/2 := hf
    have hle := (div_le_iff₀ hN).mp he
    exact_mod_cast (show 2*(Bad.card:ℝ) ≤ Fintype.card X by linarith)
  obtain ⟨T,hT⟩ := format_cover_translate hc Bad hB
  let k (x : X) := (hT x).choose
  have hs (x : X) : BinarySuccess G f (x + T (k x)) := by
    simpa only [k,Bad,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using (hT x).choose_spec
  let h := Nat.clog 2 (r+1)
  obtain ⟨E⟩ : Nonempty (Fin (r+1) ↪ Digits 2 h) :=
    Function.Embedding.nonempty_of_card_le (by simpa [h] using Nat.le_pow_clog (by decide : 1<2) (r+1))
  let sent := wireLabels G (d := d) (b := b) (p := 2) (q := 2) (v := 0) rfl
  let broadcast (x : X) := sent (run G f x 0)
  let select (i : Fin s) (w : Digits 2 (b 0)) (y : ∀ j : S i, Digits 2 (d j)) :=
    if h : ∃ z : X, BinarySuccess G f z ∧ broadcast z = w ∧ (∀ j : S i, z j = y j)
    then h.choose i else 0
  have hselect (i : Fin s) {z : X} (hz : BinarySuccess G f z) :
      select i (broadcast z) (fun j => z j) = z i := by
    let e : ∃ x : X, BinarySuccess G f x ∧ broadcast x = broadcast z ∧ (∀ j : S i, x j = z j) :=
      ⟨z,hz,rfl,fun _ => rfl⟩
    unfold select
    rw [dite_eq_left e]
    exact successful_decode f i e.choose_spec.1 hz (sent.injective e.choose_spec.2.1)
      (fun j hj => e.choose_spec.2.2 ⟨j,hj⟩)
  let F : IndexFamily S (fun i => Digits 2 (d i)) (Digits 2 (h+b 0)) :=
    ⟨fun x => Fin.addCases (E (k x)) (broadcast (x+T (k x))), fun i p =>
      let j := Function.invFun E (fun t => p.1 (Fin.castAdd (b 0) t))
      select i (fun t => p.1 (Fin.natAdd h t)) (fun v => p.2 v + T j v) - T j i⟩
  have hF (x : X) (i : Fin s) : F.read i (F.send x, fun j => x j) = x i := by
    have he : Function.invFun E (E (k x)) = k x := Function.leftInverse_invFun E.injective _
    simp only [F,Fin.addCases_left,Fin.addCases_right,he]
    change select i (broadcast (x+T (k x))) (fun j => (x+T (k x)) j) - T (k x) i = x i
    rw [hselect i (hs x)]
    exact add_sub_cancel_right _ _
  let c := fun _ : Fin (s+1) => h+b 0
  let wire := wireLabels G (d := d) (b := c) (p := 2) (q := 2) (v := 0) rfl
  let read (i : Fin s) := demandLabels G (d := d) (b := c) (p := 2) (q := 2) (index_demand S i)
  refine ⟨F.diagram S wire read,fun x v i hi => ?_⟩
  cases v using Fin.cases with
  | zero => cases hi
  | succ j =>
    have hij : j = i := Option.some.inj hi
    subst i
    apply (read j).injective
    rw [F.diagram_read S, hF]
    exact (demandLabels_wanted G hi x).symm

private theorem index_header_limit {D : ℕ → ℕ} {N : ℕ → ℝ} {z : ℝ}
    (hN : ∀ j, 0 < N j) (hNt : Tendsto N atTop atTop)
    (hD : Tendsto (fun j => (D j:ℝ)/N j) atTop (𝓝 z)) :
    Tendsto (fun j => (Nat.clog 2 (D j+1):ℝ)/N j) atTop (𝓝 0) := by
  let H (d : ℕ) := Nat.clog 2 (d+1)
  have hz : 0 ≤ z := ge_of_tendsto hD (Eventually.of_forall fun j => div_nonneg (Nat.cast_nonneg _) (hN j).le)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := ε/(2*(z+1))
  have ht : 0 < t := by unfold t; positivity
  have hH : Tendsto (fun d => (H d:ℝ)/d) atTop (𝓝 0) := by simpa [H] using format_header_negligible 1
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((hH.eventually (gt_mem_nhds ht)).and (eventually_gt_atTop (0:ℕ)))
  have htail := (hNt.const_div_atTop (H B : ℝ)).eventually (gt_mem_nhds hε)
  filter_upwards [hD.eventually (gt_mem_nhds (show z < z+1 by linarith)),htail] with j hj hsmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (hN j).le)]
  change (H (D j):ℝ)/N j < ε
  by_cases h : B ≤ D j
  · obtain ⟨ha,hp⟩ := hB _ h
    have hpos : (0:ℝ) < D j := by exact_mod_cast hp
    have hb := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hpos).mp ha).le (inv_nonneg.mpr (hN j).le)
    rw [← div_eq_mul_inv,← div_eq_mul_inv,mul_div_assoc] at hb
    refine hb.trans_lt ((mul_lt_mul_of_pos_left hj ht).trans ?_)
    have heq : t*(z+1) = ε/2 := by unfold t; field_simp
    rw [heq]; linarith
  · have hm : H (D j) ≤ H B := Nat.clog_mono_right _ (by omega)
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (hN j).le).trans_lt hsmall

theorem index_discrete_regions (S : SideInfo s) :
    DiscreteVanishingRegion (indexDAG S) = DiscreteRegion (indexDAG S) := by
  let G := indexDAG S
  refine le_antisymm ?_ (discreteRegion_subset_vanishing G)
  rw [discrete_region_eq_closure_limits]
  apply closure_mono
  rintro u ⟨d,b,N,f,hN,hNt,hE,hRate⟩
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (hE.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  let k (j : ℕ) := j+j₀
  have hkt : Tendsto k atTop atTop := tendsto_add_atTop_nat j₀
  choose g hg using fun j => index_error_remove (f (k j)) (hj₀ _ (Nat.le_add_left _ _)).le
  refine ⟨d ∘ k,fun j _ => Nat.clog 2 ((∑ i, d (k j) i)+1)+b (k j) 0,N ∘ k,
    fun j => hN _,hNt.comp hkt,fun j => ⟨g j,hg j⟩,?_⟩
  have hd := tendsto_pi_nhds.mp hRate.fst_nhds
  have hsum : Tendsto (fun j => (↑(∑ i, d j i : ℕ):ℝ)/N j) atTop (𝓝 (∑ i, u.1 i)) := by
    simpa only [normalized,Nat.cast_sum,Finset.sum_div] using tendsto_finsetSum Finset.univ (fun i _ => hd i)
  have hh := (index_header_limit hN hNt hsum).comp hkt
  apply Tendsto.prodMk_nhds (hRate.fst_nhds.comp hkt)
  apply tendsto_pi_nhds.mpr
  intro w
  have hw := (tendsto_pi_nhds.mp hRate.snd_nhds w).comp hkt
  have he := hh.add hw
  simpa only [normalized,Function.comp_def,Nat.cast_add,add_div,castWire_unique S w,zero_add] using he

theorem common_dimension_index (hK : IsCompact K) {μ : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0)
    (h₀ : 0 < assouadDim K) (h₁ : assouadDim K < 1)
    (h : HasInformationDimension μ (assouadDim K)) : ExactRegion (indexDAG S) K = RobustRegion (indexDAG S) μ :=
  (common_dimension_regions (indexDAG S) hK hμ h₀ h₁ h).2.2.mpr (index_discrete_regions S).symm

#print axioms Network.Source.index_discrete_regions
#print axioms Network.Source.common_dimension_index
end Network.Source
