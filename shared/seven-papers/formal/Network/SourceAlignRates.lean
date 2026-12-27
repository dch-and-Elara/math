import Network.SourceAlignMSE

namespace Network.Source
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal

variable {s : ℕ} {V : Type} [Fintype V] (S : SideGraph V) (e : V ≃ Fin s)

omit [Fintype V] in
theorem align_population (d : Fin s → ℕ) (v : V) :
    Align.population (fun i : SourceCoord d => e.symm i.1 = v) = d (e v) := by
  classical
  let E : {i : SourceCoord d // e.symm i.1 = v} ≃ Fin (d (e v)) :=
    { toFun := fun i => Fin.cast (congrArg d (by simpa using congrArg e i.property)) i.val.2
      invFun := fun j => ⟨⟨e v,j⟩,e.symm_apply_apply v⟩
      left_inv := by
        rintro ⟨⟨i,j⟩,hi⟩
        have he : i = e v := by simpa using congrArg e hi
        subst i
        rfl
      right_inv := fun _ => rfl }
  rw [Align.population,Align.size,Fintype.card_congr E,Fintype.card_fin]

omit [Fintype V] in
theorem align_sequence {u : Rate (indexDAG (numberedSide S e))} {i : Fin s}
    (hi : 0 < u.1 i) (hu : u ∈ RobustLimits (indexDAG (numberedSide S e)) (intervalUniform 0 1)) :
    Nonempty (Align.Sequence S (fun v => u.1 (e v)) (u.2 (castWire (numberedSide S e)))) := by
  let T := numberedSide S e
  let G := indexDAG T
  obtain ⟨d,b,N,L,f,hN,hNt,hL,he,hu⟩ := hu
  have hs0 := (continuous_fst : Continuous (Prod.fst : Rate G → Fin s → ℝ)).continuousAt.tendsto.comp hu
  have hw0 := (continuous_snd : Continuous (Prod.snd : Rate G → Wire G → ℝ)).continuousAt.tendsto.comp hu
  have hsrc (i : Fin s) : Tendsto (fun j => (d j i:ℝ)/N j) atTop (𝓝 (u.1 i)) := by
    have h := tendsto_pi_nhds.mp hs0 i
    exact h
  have hwire : Tendsto (fun j => (b j 0:ℝ)/N j) atTop (𝓝 (u.2 (castWire T))) := by
    have h := tendsto_pi_nhds.mp hw0 (castWire T)
    exact h
  obtain ⟨j₀,hj⟩ := eventually_atTop.mp ((hsrc i).eventually (lt_mem_nhds hi))
  let k (j : ℕ) := j+j₀
  have hkt : Tendsto k atTop atTop := tendsto_add_atTop_nat j₀
  have hd (j : ℕ) : 0 < Align.size (SourceCoord (d (k j))) := by
    have h := (div_pos_iff_of_pos_right (hN (k j))).mp (hj (k j) (Nat.le_add_left j₀ j))
    rw [align_size]
    exact h.trans_le (Finset.single_le_sum (f := fun v => (d (k j) v:ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i))
  let K : ℝ := (runGain G L 0:ℝ) + ∑ v, (L v:ℝ)
  have hK (v) : (L v:ℝ) ≤ K :=
    (Finset.single_le_sum (f := fun v => (L v:ℝ)) (fun _ _ => NNReal.coe_nonneg _)
      (Finset.mem_univ v)).trans (le_add_of_nonneg_left (runGain G L 0).coe_nonneg)
  have hK' : (runGain G L 0:ℝ) ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _)
  let c (j : ℕ) := alignCode S e (f (k j))
  have hc (j) : Align.Gain (c j) K := alignCode_gain S e (hL (k j)) hK hK'
  refine ⟨{
    X := ⟨fun j => SourceCoord (d (k j)),fun _ => inferInstance⟩
    Y := ⟨fun j => Fin (b (k j) 0),fun _ => inferInstance⟩
    g := fun _ i => e.symm i.1
    c := c
    K := K
    s := N ∘ k
    gain := hc
    nonneg := (runGain G L 0).coe_nonneg.trans hK'
    pos := fun j => hN (k j)
    grow := hNt.comp hkt
    inputs := hd
    source := ?_
    wire := ?_
    robust := ?_ }⟩
  · intro v
    simpa only [align_population e,Function.comp_def] using (hsrc (e v)).comp hkt
  · simpa only [Align.size,Fintype.card_fin,Function.comp_def] using hwire.comp hkt
  · have hm := (ENNReal.continuousAt_toReal (by norm_num : (0:ℝ≥0∞) ≠ ∞)).tendsto.comp (he.comp hkt)
    have hm' (j) : (normalizedMSE G (intervalUniform 0 1) (f (k j))).toReal = Align.mse (c j) := by
      rw [← align_mse S e (hL (k j)) (hd j),ENNReal.toReal_ofReal]
      exact div_nonneg (integral_nonneg fun x => Align.sq_nn _) (hd j).le
    rw [ENNReal.toReal_zero] at hm
    exact hm.congr hm'

theorem index_uniform_rows (A : Align.Inputs) {u : Rate (indexDAG (numberedSide S e))} {i : Fin s}
    (hi : 0 < u.1 i) (hu : u ∈ RobustLimits (indexDAG (numberedSide S e)) (intervalUniform 0 1)) :
    ∃ r : Align.Sequence S (fun v => u.1 (e v)) (u.2 (castWire (numberedSide S e))),
      ∃ B : Align.Affiliated r.X r.Y r.s,
        Nonempty (Align.Rows B.dim S (fun v => u.1 (e v)) (u.2 (castWire (numberedSide S e)))) := by
  obtain ⟨r⟩ := align_sequence S e hi hu
  exact Align.robust_rows A r

/-- Both the positive-source and the zero-source boundary have a row diagram
    with the prescribed real normalization and the actual broadcast corner. -/
theorem index_uniform_rows_all (A : Align.Inputs) {u : Rate (indexDAG (numberedSide S e))}
    (hu : u ∈ RobustLimits (indexDAG (numberedSide S e)) (intervalUniform 0 1)) :
    ∃ (X Y : Align.Widths) (N : ℕ → ℝ), (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
      Tendsto (fun j => Align.size (Y.atN j)/N j) atTop (𝓝 (u.2 (castWire (numberedSide S e)))) ∧
      ∃ B : Align.Affiliated X Y N,
        Nonempty (Align.Rows B.dim S (fun v => u.1 (e v)) (u.2 (castWire (numberedSide S e)))) := by
  by_cases hp : ∃ i, 0 < u.1 i
  · obtain ⟨i,hi⟩ := hp
    obtain ⟨r,B,hB⟩ := index_uniform_rows S e A hi hu
    exact ⟨r.X,r.Y,r.s,r.pos,r.grow,r.wire,B,hB⟩
  let G := indexDAG (numberedSide S e)
  let β := u.2 (castWire (numberedSide S e))
  obtain ⟨d,b,N,_,_,hN,hNt,_,_,hr⟩ := hu
  have hs (i : Fin s) : Tendsto (fun j => (d j i:ℝ)/N j) atTop (𝓝 (u.1 i)) :=
    tendsto_pi_nhds.mp ((continuous_fst : Continuous (Prod.fst : Rate G → Fin s → ℝ)).continuousAt.tendsto.comp hr) i
  have hz (i : Fin s) : u.1 i = 0 := le_antisymm (le_of_not_gt fun hi => hp ⟨i,hi⟩)
    (ge_of_tendsto (hs i) (Eventually.of_forall fun j => div_nonneg (Nat.cast_nonneg _) (hN j).le))
  have hwire : Tendsto (fun j => (b j 0:ℝ)/N j) atTop (𝓝 β) :=
    tendsto_pi_nhds.mp ((continuous_snd : Continuous (Prod.snd : Rate G → Wire G → ℝ)).continuousAt.tendsto.comp hr)
      (castWire (numberedSide S e))
  have hsrc : Tendsto (fun j => Align.size (SourceCoord (d j))/N j) atTop (𝓝 0) := by
    have ht := tendsto_finsetSum Finset.univ (fun i _ => hz i ▸ hs i)
    simpa only [align_size,Finset.sum_div,Finset.sum_const_zero] using ht
  obtain ⟨j₀,hj⟩ := eventually_atTop.mp ((hsrc.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).and
    (hwire.eventually (gt_mem_nhds (lt_add_one β))))
  let k (j : ℕ) := j+j₀
  have hk : Tendsto k atTop atTop := tendsto_add_atTop_nat j₀
  let X : Align.Widths := ⟨fun j => SourceCoord (d (k j)),fun _ => inferInstance⟩
  let Y : Align.Widths := ⟨fun j => Fin (b (k j) 0),fun _ => inferInstance⟩
  have hw : Tendsto (fun j => Align.size (Y.atN j)/(N ∘ k) j) atTop (𝓝 β) := by
    simpa only [Y,Align.size,Fintype.card_fin,Function.comp_def] using hwire.comp hk
  have hb : ∃ C, ∀ j, Align.size (X.atN j) ≤ C*(N ∘ k) j ∧ Align.size (Y.atN j) ≤ C*(N ∘ k) j := by
    refine ⟨max 1 (β+1),fun j => ?_⟩
    have hj' := hj (k j) (Nat.le_add_left _ _)
    refine ⟨(div_le_iff₀ (hN _)).mp (hj'.1.le.trans (le_max_left _ _)),(div_le_iff₀ (hN _)).mp ?_⟩
    simpa only [Y,Align.size,Fintype.card_fin] using hj'.2.le.trans (le_max_right 1 (β+1))
  obtain ⟨B⟩ := Align.padded (Align.normalized A.gaussian A.tracial) X Y (N ∘ k)
    (fun j => hN (k j)) (hNt.comp hk) hb
  let Q := B.rep true true (Align.full Y)
  have hQ : Q*Q = Q := (B.mul true true true _ _ (Align.full_bd Y) (Align.full_bd Y)).symm.trans
    (congrArg _ (Align.full_right _))
  have hQw : B.dim.dim (Align.ideal Q) = β := by
    apply B.trace true (fun _ _ => True)
    apply hw.congr
    intro j
    have he : Align.population (fun _ : (Align.corner X Y true).atN j => True) = Align.size (Y.atN j) := by
      unfold Align.population Align.size
      congr 1
      exact @Fintype.card_congr _ _
        (@Subtype.fintype _ _ (fun _ => Classical.propDecidable True) ((Align.corner X Y true).fin j))
        (Y.fin j) (Equiv.subtypeUnivEquiv (α := Y.atN j) (fun _ => True.intro))
    rw [he]
  have h0 : B.dim.dim (Align.ideal 0) = 0 := by
    rw [Align.ideal,show Align.left (0 : B.R) = 0 from by ext; simp [Align.left],LinearMap.range_zero,B.dim.bot]
  refine ⟨X,Y,N ∘ k,fun j => hN (k j),hNt.comp hk,hw,B,
    ⟨⟨fun _ => 0,Q,0,by simp,by simp,hQ,fun v => (h0.trans (hz (e v)).symm),hQw,by simp,by simp,fun v => ?_⟩⟩⟩
  exact ⟨0,0,by simp⟩

theorem index_uniform_closed_constraint (A : Align.Inputs)
    (C : Set ((V → ℝ) × ℝ)) (hC : IsClosed C)
    (valid : ∀ (z : (V → ℝ) × ℝ) (X Y : Align.Widths) (N : ℕ → ℝ)
      (B : Align.Affiliated X Y N), Align.Rows B.dim S z.1 z.2 → z ∈ C) :
    RobustRegion (indexDAG (numberedSide S e)) (intervalUniform 0 1) ⊆
      (fun u => ((fun v => u.1 (e v)),u.2 (castWire (numberedSide S e)))) ⁻¹' C := by
  apply closure_minimal _ (hC.preimage (by fun_prop))
  intro u hu
  obtain ⟨X,Y,N,_,_,_,B,⟨D⟩⟩ := index_uniform_rows_all S e A hu
  exact valid _ X Y N B D

theorem fano_uniform_vector_dag (A : Align.Inputs) (q : ℕ)
    {z : Rate (indexDAG (fanoIndex q))} {a : ℝ}
    (hz : z ∈ RobustRegion (indexDAG (fanoIndex q)) (intervalUniform 0 1))
    (ha : ∀ i, a ≤ z.1 i) : ((58:ℝ)/19)^q * a ≤ z.2 (castWire (fanoIndex q)) := by
  let S := fanoIndex q
  let G := indexDAG S
  let C := ((58:ℝ)/19)^q
  let B := {u : Rate G | ∃ i, C * u.1 i ≤ u.2 (castWire S)}
  have hB : IsClosed B := by
    simp only [B,Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun _ => isClosed_le (by fun_prop) (by fun_prop)
  have hsub : RobustLimits G (intervalUniform 0 1) ⊆ B := by
    intro u hu
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ u.1
      ⟨⟨0,by positivity⟩,Finset.mem_univ _⟩
    refine ⟨i,?_⟩
    by_cases hp : 0 < u.1 i
    · obtain ⟨r⟩ := align_sequence (fanoPower q) (fanoNumbering q) hp hu
      exact Align.fano_vector A q r (fun v => hi (fanoNumbering q v) (Finset.mem_univ _))
    · obtain ⟨d,b,N,L,f,hN,hNt,hL,he,hr⟩ := hu
      have hw0 := (continuous_snd : Continuous (Prod.snd : Rate G → Wire G → ℝ)).continuousAt.tendsto.comp hr
      have hw : Tendsto (fun j => (b j 0:ℝ)/N j) atTop (𝓝 (u.2 (castWire S))) := by
        have h := tendsto_pi_nhds.mp hw0 (castWire S)
        exact h
      have hn : 0 ≤ u.2 (castWire S) := ge_of_tendsto hw
        (Eventually.of_forall fun j => div_nonneg (Nat.cast_nonneg _) (hN j).le)
      exact (mul_nonpos_of_nonneg_of_nonpos (by unfold C; positivity) (not_lt.mp hp)).trans hn
  obtain ⟨i,hi⟩ := closure_minimal hsub hB hz
  exact (mul_le_mul_of_nonneg_left (ha i) (by positivity)).trans hi

theorem fano_uniform_robust (A : Align.Inputs) (q : ℕ) {c : ℝ}
    (hc : c ∈ symmetricCosts (fanoIndex q) (RobustRegion (indexDAG (fanoIndex q)) (intervalUniform 0 1))) :
    ((58:ℝ)/19)^q ≤ c := by
  simpa only [mul_one,ray] using fano_uniform_vector_dag A q hc (a := 1) (fun _ => le_rfl)

#print axioms Network.Source.fano_uniform_robust
#print axioms Network.Source.index_uniform_rows
#print axioms Network.Source.index_uniform_rows_all
#print axioms Network.Source.index_uniform_closed_constraint
#print axioms Network.Source.fano_uniform_vector_dag
end Network.Source
