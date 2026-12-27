import Network.SourceIndex

namespace Network.Source
open Filter Finset Set
open scoped _root_.Topology

variable {s : ℕ} {S : SideInfo s} (T : AcyclicSelection S)
  {d : Fin s → ℕ} {b : Fin (s+1) → ℕ}

private theorem pi_card_bits {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ) :
    Fintype.card ((i : V) → Digits 2 (d i)) = 2^(∑ i, d i) := by
  classical
  rw [Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  exact digits_card _ _

/-- Acyclic converse with unequal source widths. It is needed because
    equal limiting rates need not come from equal finite widths. -/
theorem index_acyclic (f : Discrete (indexDAG S) d b 2 2)
    (herr : binaryBlockError (indexDAG S) f < 1/2) : ∑ i ∈ T.selected, d i ≤ b 0 := by
  classical
  let G := indexDAG S
  let good := univ.filter (BinarySuccess G f)
  let bad := univ.filter fun x => ¬BinarySuccess G f x
  let out := T.selectedᶜ
  let g (x : ↥good) : Digits 2 (b 0) × ((i : out) → Digits 2 (d i)) :=
    (wireLabels G (v := 0) rfl (run G f x.val 0),fun i => x.val i)
  have hg : Function.Injective g := by
    intro x y he
    have hw : run G f x.val 0 = run G f y.val 0 :=
      (wireLabels G rfl).injective (congrArg Prod.fst he)
    apply Subtype.ext
    funext i
    induction i using (measure T.rank).wf.induction with
    | h i ih =>
      by_cases hi : i ∈ T.selected
      · apply successful_decode f i (mem_filter.mp x.property).2 (mem_filter.mp y.property).2 hw
        intro j hj
        by_cases hj' : j ∈ T.selected
        · exact ih j (T.side_earlier i hi j hj' hj)
        · exact congrFun (congrArg Prod.snd he) ⟨j,mem_compl.mpr hj'⟩
      · exact congrFun (congrArg Prod.snd he) ⟨i,mem_compl.mpr hi⟩
  have hcard : good.card ≤ 2^(b 0 + ∑ i ∈ out, d i) := by
    have hh := Fintype.card_le_of_injective g hg
    rw [Fintype.card_coe,Fintype.card_prod,digits_card,pi_card_bits (fun i : out => d i),
      Finset.sum_coe_sort,← pow_add] at hh
    exact hh
  have heq : good.card + bad.card = Fintype.card (BinarySources d) := by
    simpa only [card_univ] using card_filter_add_card_filter_not (s := univ) (BinarySuccess G f)
  have hN : Fintype.card (BinarySources d) = 2^(∑ i, d i) := pi_card_bits d
  have hb : bad.card * 2 < Fintype.card (BinarySources d) := by
    have hn : (0:ℝ) < Fintype.card (BinarySources d) := Nat.cast_pos.mpr Fintype.card_pos
    have h := (div_lt_iff₀ hn).mp herr
    have h' : (bad.card : ℝ) * 2 < Fintype.card (BinarySources d) := by
      change (bad.card : ℝ) < 1/2 * Fintype.card (BinarySources d) at h
      linarith
    exact_mod_cast h'
  by_contra! hn
  have hsum : b 0 + (∑ i ∈ out, d i) + 1 ≤ ∑ i, d i := by
    have hh : (∑ i ∈ T.selected, d i) + ∑ i ∈ out, d i = ∑ i, d i :=
      sum_add_sum_compl T.selected d
    omega
  have hsize : good.card * 2 ≤ Fintype.card (BinarySources d) := by
    rw [hN]
    refine (Nat.mul_le_mul_right _ hcard).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hsum
  omega

theorem acyclic_region {z : Rate (indexDAG S)}
    (hz : z ∈ DiscreteVanishingRegion (indexDAG S)) :
    ∑ i ∈ T.selected, z.1 i ≤ z.2 (castWire S) := by
  let G := indexDAG S
  let U := {z : Rate G | ∑ i ∈ T.selected, z.1 i ≤ z.2 (castWire S)}
  have hclosed : IsClosed U := isClosed_le (by fun_prop) (by fun_prop)
  have hsub : DiscreteVanishingLimits G ⊆ U := by
    rintro u ⟨d,b,N,f,hN,_,he,hu⟩
    apply hclosed.mem_of_tendsto hu
    filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with j hj
    change ∑ i ∈ T.selected, (d j i : ℝ) / N j ≤ (b j 0 : ℝ) / N j
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (index_acyclic T _ hj)) (hN j).le
  exact closure_minimal hsub hclosed hz

variable {V : Type} {A : SideGraph V}

noncomputable def numberSelection (U : AcyclicSelection A) (e : V ≃ Fin s) :
    AcyclicSelection (numberedSide A e) where
  selected := U.selected.map e.toEmbedding
  rank i := U.rank (e.symm i)
  depth := U.depth
  rank_lt := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    simpa using U.rank_lt v hv
  side_earlier := by
    intro i hi j hj he
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hj
    simp only [numberedSide,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] at he ⊢
    obtain ⟨k,hk,he⟩ := mem_map.mp he
    have h : k = w := e.injective he
    exact U.side_earlier v hv w hw (h ▸ hk)

theorem fano_ray_lower (q : ℕ) {a c : ℝ}
    (hz : ray (fanoIndex q) a c ∈ DiscreteVanishingRegion (indexDAG (fanoIndex q))) :
    (3:ℝ)^q * a ≤ c := by
  have h := acyclic_region (numberSelection (fanoPowerAcyclic q) (fanoNumbering q)) hz
  simpa [ray,numberSelection,fanoPowerAcyclic_card] using h

#print axioms Network.Source.acyclic_region
#print axioms Network.Source.fano_ray_lower
end Network.Source
