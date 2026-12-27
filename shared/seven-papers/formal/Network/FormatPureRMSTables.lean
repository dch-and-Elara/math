import Network.FormatPureRMSSlots

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal

variable {s n : ℕ} {G : Topology s n} {d a : Fin s → ℕ} {b : Fin n → ℕ}

noncomputable def formatPurePrefixRisk (B : ℕ) (δ : ℝ) (a : Fin s → ℕ) : ℝ :=
  ∑ i, 4*(B:ℝ)/((a i:ℝ)*δ^2)

/-- Independently address each group using its own fine labels. A fixed
    translation for each repeated discrete block controls the block error
    under the actual source law while retaining each conditional injection. -/
theorem format_pure_step_table {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (base : Discrete G d b 2 2)
    (B : ℕ) [NeZero B] (j k : ℕ) {δ r : ℝ} (hδ : 0 < δ)
    (hr : (formatPrefixEntropy μ B (j+1)-formatPrefixEntropy μ B j)*Real.log 2 + δ ≤ r)
    (hbits : ∀ i, Real.exp (a i*r) ≤ (2:ℝ)^(k*d i)) :
    ∃ (E : ∀ i, (Fin (a i) → Fin (B^(j+1))) → Fin k → Digits 2 (d i)) (U : Set (Source a)),
      MeasurableSet U ∧ (iidSource μ a).real Uᶜ ≤
        formatPurePrefixRisk B δ a + k*binaryBlockError G base ∧
      (∀ x ∈ U, ∀ l, BinarySuccess G base (fun i => E i (wordLabel (formatPrefix B (j+1)) (x i)) l)) ∧
      (∀ i x y, x ∈ U → y ∈ U → Supported (Icc 0 1) x → Supported (Icc 0 1) y →
        wordLabel (formatPrefix B j) (x i) = wordLabel (formatPrefix B j) (y i) →
        E i (wordLabel (formatPrefix B (j+1)) (x i)) = E i (wordLabel (formatPrefix B (j+1)) (y i)) →
        wordLabel (formatPrefix B (j+1)) (x i) = wordLabel (formatPrefix B (j+1)) (y i)) := by
  classical
  have ht (i : Fin s) : ∃ (e : (Fin (a i) → Fin (B^(j+1))) → Digits 2 (k*d i))
      (Bad : Set (Block (a i))), MeasurableSet Bad ∧
      (Measure.pi (fun _ : Fin (a i) => μ)).real Bad ≤ 4*B/(a i*δ^2) ∧
      ∀ x y : Block (a i), (∀ k, x k ∈ Icc (0:ℝ) 1) → (∀ k, y k ∈ Icc (0:ℝ) 1) →
        x ∉ Bad → y ∉ Bad → wordLabel (formatPrefix B j) x = wordLabel (formatPrefix B j) y →
        e (wordLabel (formatPrefix B (j+1)) x) = e (wordLabel (formatPrefix B (j+1)) y) →
        wordLabel (formatPrefix B (j+1)) x = wordLabel (formatPrefix B (j+1)) y := by
    by_cases hi : a i = 0
    · refine ⟨fun _ => 0,∅,MeasurableSet.empty,by simp [hi],?_⟩
      have : IsEmpty (Fin (a i)) := by rw [hi]; infer_instance
      intro x y _ _ _ _ _ _
      exact Subsingleton.elim _ _
    · exact format_prefix_typical_table hμ B j (a i) (k*d i) (Nat.pos_of_ne_zero hi) hδ hr (hbits i)
  choose e Bad hBad hmass hinj using ht
  let ν := iidSource μ a
  let Z (l : Fin k) (x : Source a) : BinarySources d := fun i h =>
    e i (wordLabel (formatPrefix B (j+1)) (x i)) (finProdFinEquiv (l,h))
  let Nbad := Finset.univ.filter (fun x : BinarySources d => ¬ BinarySuccess G base x)
  have hZ (l : Fin k) : Measurable (Z l) := Measurable.of_eval fun i =>
    (measurable_of_finite (fun w => fun h => e i w (finProdFinEquiv (l,h)))).comp
      ((measurable_wordLabel (formatPrefix_measurable B (j+1))).comp (measurable_pi_apply i))
  choose shift hshift using fun l => choose_translation ν (Z l)
    (fun w => hZ l (measurableSet_singleton w)) Nbad
  let Bad₁ := ⋃ i, Function.eval i ⁻¹' Bad i
  let Bad₂ := ⋃ l : Fin k, {x | Z l x + shift l ∈ Nbad}
  let E (i : Fin s) (w : Fin (a i) → Fin (B^(j+1))) (l : Fin k) (h : Fin (d i)) :=
    e i w (finProdFinEquiv (l,h)) + shift l i h
  have hm₁ : MeasurableSet Bad₁ := MeasurableSet.iUnion fun i => (measurable_pi_apply i) (hBad i)
  have hm₂ : MeasurableSet Bad₂ := MeasurableSet.iUnion fun l =>
    hZ l ((Set.toFinite {w | w + shift l ∈ Nbad}).measurableSet)
  refine ⟨E,(Bad₁ ∪ Bad₂)ᶜ,(hm₁.union hm₂).compl,?_,?_,?_⟩
  · rw [compl_compl]
    apply (measureReal_union_le _ _).trans
    apply add_le_add
    · apply (measureReal_iUnion_fintype_le _).trans
      apply Finset.sum_le_sum
      intro i _
      change (Measure.pi (fun i => Measure.pi (fun _ : Fin (a i) => μ))).real
        (Function.eval i ⁻¹' Bad i) ≤ _
      rw [(measurePreserving_eval (fun i => Measure.pi (fun _ : Fin (a i) => μ)) i).measureReal_preimage
        (hBad i).nullMeasurableSet]
      exact hmass i
    · apply (measureReal_iUnion_fintype_le _).trans
      calc
        _ ≤ ∑ _l : Fin k, binaryBlockError G base := Finset.sum_le_sum fun l _ => hshift l
        _ = _ := by simp [nsmul_eq_mul]
  · intro x hx l
    by_contra hn
    apply hx
    exact Or.inr (mem_iUnion.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩)
  · intro i x y hx hy hxs hys hp he
    apply hinj i _ _ (hxs i) (hys i)
      (fun h => hx (Or.inl (mem_iUnion.mpr ⟨i,h⟩)))
      (fun h => hy (Or.inl (mem_iUnion.mpr ⟨i,h⟩))) hp
    funext z
    obtain ⟨⟨l,h⟩,rfl⟩ := finProdFinEquiv.surjective z
    exact add_right_cancel (congrFun (congrFun he l) h)

/-- A finite horizon of conditional prefix tables. Whole repetitions of
    the base diagram occupy the same position at every gate, including
    when a particular wire or source has width zero. -/
theorem format_pure_prefix_horizon {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (P : FormatPureSources G)
    {B M : ℕ} [NeZero B] (hB : 1 < B) (hsep : ((M:ℝ)/(1-(B:ℝ)⁻¹))*(B:ℝ)⁻¹ ≤ 1/2)
    (base : Discrete G d b 2 2) {T : ℕ} (hT : 0 < T)
    (hwire : ∀ v, G.demand v = none → 2^(T*b v) ≤ M^c v)
    (J D : ℕ) (blocks : ℕ → ℕ)
    (hslot : ∀ j ≤ J, formatPacketOffset blocks j ≤ (j+D)*T)
    {δ : ℝ} (hδ : 0 < δ) (r : ℕ → ℝ)
    (hr : ∀ j, (formatPrefixEntropy μ B (j+1)-formatPrefixEntropy μ B j)*Real.log 2 + δ ≤ r j)
    (hbits : ∀ j i, Real.exp (a i*r j) ≤ (2:ℝ)^(blocks j*d i)) :
    let ρ := (B:ℝ)⁻¹
    let C := max (ρ^D)⁻¹ ((M:ℝ)/(1-ρ))
    ∃ f : Analog G a c, FormatPureAdmissible P (M/(1-ρ)) (fun _ => Real.toNNReal (2*C)) f ∧
      normalizedMSE G μ f ≤ (n:ℝ≥0∞) * (ENNReal.ofReal ((ρ^J)^2) + ENNReal.ofReal
        (J*formatPurePrefixRisk B δ a + (formatPacketOffset blocks J)*binaryBlockError G base)) := by
  classical
  choose E U hU hmass hgood hinj using fun j : Fin J =>
    format_pure_step_table hμ base B j (blocks j) hδ (hr j) (hbits j)
  let ν := iidSource μ a
  let V : Set (Source a) := {x | Supported (Icc 0 1) x}
  let Good := V ∩ ⋂ j, U j
  have hV : MeasurableSet V := by
    have he : V = Set.univ.pi (fun i : Fin s => Set.univ.pi fun _ : Fin (a i) => Icc (0:ℝ) 1) := by
      ext x
      simp only [V,mem_ofPred_eq,Supported,Set.mem_pi,mem_univ,true_implies]
    rw [he]
    exact MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hG : MeasurableSet Good := hV.inter (.iInter hU)
  let packet (i : Fin s) (x : Block (a i)) (k : Fin (d i)) (j : Fin J) : Digits 2 (blocks j) :=
    fun l => E j i (wordLabel (formatPrefix B (j.val+1)) x) l k
  let enc (i : Fin s) (x : Block (a i)) (l : ℕ) (z : Fin (T*d i)) : Fin 2 :=
    let lk := finProdFinEquiv.symm z
    formatPacketBits blocks J (packet i x lk.2) (l*T+lk.1.val)
  have hme (i : Fin s) (l : ℕ) : Measurable (fun x => enc i x l) := by
    apply Measurable.of_eval
    intro z
    dsimp only [enc]
    apply formatPacketBits_measurable
    intro j w
    exact (measurable_of_finite (fun u => E j i u w (finProdFinEquiv.symm z).2)).comp
      (measurable_wordLabel (formatPrefix_measurable B (j.val+1)))
  let base' := discreteParallel G base T
  have hprefix (v : DemandGate G) (x y : Source a) (hx : x ∈ Good) (hy : y ∈ Good) :
      ∀ k ≤ J, (∀ l < k+D, run G base' (fun i => enc i (x i) l) v =
        run G base' (fun i => enc i (y i) l) v) →
      wordLabel (formatPrefix B k) (x (demandGroup G v)) =
        wordLabel (formatPrefix B k) (y (demandGroup G v)) := by
    let i := demandGroup G v
    have hv := demandGroup_spec G v
    intro k
    induction k with
    | zero =>
      intro _ _
      funext l
      have : Subsingleton (Fin (B^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim (α := Fin (B^0)) _ _
    | succ k ih =>
      intro hk hra
      let j : Fin J := ⟨k,by omega⟩
      have hpre := ih (by omega) (fun l hl => hra l (by omega))
      apply hinj j i x y (mem_iInter.mp hx.2 j) (mem_iInter.mp hy.2 j) hx.1 hy.1 hpre
      funext l
      let pos := formatPacketOffset blocks k + l.val
      let slot := pos/T
      let within : Fin T := ⟨pos%T,Nat.mod_lt _ hT⟩
      have hpos : pos < (k+1+D)*T := by
        apply lt_of_lt_of_le _ (hslot (k+1) hk)
        rw [formatPacketOffset_succ]
        exact Nat.add_lt_add_left l.isLt _
      have hs : slot < k+1+D := (Nat.div_lt_iff_lt_mul hT).mpr hpos
      have hex (z : Source a) : (fun u t => enc u (z u) slot (finProdFinEquiv (within,t))) =
          (fun u => E j u (wordLabel (formatPrefix B (k+1)) (z u)) l) := by
        funext u t
        have he : slot*T+within.val = pos := by
          dsimp [slot,within]
          rw [Nat.mul_comm (pos/T),add_comm,Nat.mod_add_div]
        simp only [enc,Equiv.symm_apply_apply,he]
        exact formatPacketBits_read blocks J (packet u (z u) t) j l
      have hout (l' : Fin (outputDim G d b v)) := congrFun (hra slot hs) (replicatedCoord G T v (within,l'))
      have hsink : run G base (fun u => E j u (wordLabel (formatPrefix B (k+1)) (x u)) l) v =
          run G base (fun u => E j u (wordLabel (formatPrefix B (k+1)) (y u)) l) v := by
        funext l'
        simpa only [base',discreteParallel_run,hex] using hout l'
      have hgx := hgood j x (mem_iInter.mp hx.2 j) l v
      have hgy := hgood j y (mem_iInter.mp hy.2 j) l v
      rw [hgx,hgy] at hsink
      have heq := congrArg (demandLabels G hv) hsink
      simpa only [demandLabels_wanted,i] using heq
  obtain ⟨f,hf,herr,hclip⟩ := format_pure_common_slots P hB hsep base' hwire enc hme J D Good
    (fun _ hx => hx.1) hprefix
  refine ⟨f,hf,(format_pure_mse_accepted hμ f Good hG (by positivity) hclip herr).trans ?_⟩
  apply mul_le_mul_right
  apply add_le_add_right
  have hVm : ν Vᶜ = 0 := ae_iff.mp (ae_supported_iid measurableSet_Icc hμ)
  have hsub : Goodᶜ ⊆ Vᶜ ∪ ⋃ j, (U j)ᶜ := by
    intro x hx
    by_cases hp : x ∈ V
    · apply Or.inr
      have he : ¬ ∀ j, x ∈ U j := fun h => hx ⟨hp,mem_iInter.mpr h⟩
      obtain ⟨j,hj⟩ := not_forall.mp he
      exact mem_iUnion.mpr ⟨j,hj⟩
    · exact Or.inl hp
  have he := (measure_mono (μ := ν) hsub).trans (measure_union_le Vᶜ _)
  rw [hVm,zero_add] at he
  apply he.trans
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top ν _) (by
    unfold formatPurePrefixRisk binaryBlockError
    positivity)).mpr
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ j : Fin J, (formatPurePrefixRisk B δ a + blocks j*binaryBlockError G base) :=
      Finset.sum_le_sum fun j _ => hmass j
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,← Finset.sum_mul]
      congr 1
      rw [formatPacketOffset,Nat.cast_sum]
      exact congrArg (fun x => x * binaryBlockError G base) (Fin.sum_univ_eq_sum_range (fun l : ℕ => (blocks l:ℝ)) J)

#print axioms Network.format_pure_step_table
#print axioms Network.format_pure_prefix_horizon

end Network
