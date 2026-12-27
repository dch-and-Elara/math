import Network.SourceCorrection

namespace Network.Source
open MeasureTheory Filter Finset
open scoped ENNReal

variable {K : Set ℝ} (T : SeparatedPartitions K) {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {d b Q : ℕ}

noncomputable abbrev scalarBlock (μ : Measure ℝ) (d : ℕ) := Measure.pi (fun _ : Fin d => μ)

noncomputable def labelRisk {j : ℕ} (μ : Measure ℝ)
    (pred : Block d → Fin d → Fin (T.size j)) :=
  (∑ i : Fin d, (scalarBlock μ d).real {x | pred x i ≠ T.label j (x i)}) / d

set_option maxHeartbeats 1500000 in
/-- A finite conditional Fano bound on the raw product space. A zero
    correction symbol is a successful prediction. Nonzero symbols index
    children in their actual parent, not in the whole fine alphabet. -/
theorem link_fano (hμ : μ Kᶜ = 0) (l m : ℕ) (hd : 0 < d) (_hQ : 0 < Q)
    {wire : Block d → Digits Q b} (hw : Measurable wire)
    (read : (Fin d → Fin (T.size l)) × Digits Q b → Fin d → Fin (T.size (l+m))) :
    let pred := fun x => read (wordLabel (T.label l) x,wire x)
    let p := labelRisk T (j := l+m) μ pred
    0 ≤ p ∧ p ≤ 1 ∧ windowEntropy T μ l m ≤
      (b : ℝ)/d * Real.logb 2 Q + binaryEntropy p + p * m * Real.logb 2 T.branching := by
  classical
  let ν := scalarBlock μ d
  let C := wordLabel (d := d) (T.label l)
  let F := wordLabel (d := d) (T.label (l+m))
  let k := T.branching^m
  let a := partitionAncestor T l m
  let V := fiberFinset a
  let enc (i : Fin (T.size l)) : ↥(V i) ↪ Fin k :=
    (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe,Fintype.card_fin]; exact partition_ancestor_branch_bound T _ _ _)).some
  let tag (i : Fin (T.size (l+m))) := enc (a i) ⟨i,(mem_fiberFinset _ _ _).mpr rfl⟩
  have hinj (i j : Fin (T.size (l+m))) (he : a i = a j) (ht : tag i = tag j) : i = j := by
    have hh (z) (h : a i = z) : tag i = enc z ⟨i,(mem_fiberFinset _ _ _).mpr h⟩ := by
      subst z
      rfl
    rw [hh _ he] at ht
    exact congrArg Subtype.val ((enc (a j)).injective ht)
  let P := (Fin d → Fin (T.size l)) × Digits Q b
  let Z (x : Block d) : P := (C x, wire x)
  let e (x : Block d) (i : Fin d) : Fin (k+1) :=
    if read (Z x) i = F x i then 0 else (tag (F x i)).succ
  have hC : Measurable C := measurable_wordLabel (T.measurable_label _)
  have hF : Measurable F := measurable_wordLabel (T.measurable_label _)
  have hZ : Measurable Z := hC.prodMk hw
  let make (p : P × (Fin d → Fin (T.size (l+m)))) (i : Fin d) : Fin (k+1) :=
    if read p.1 i = p.2 i then 0 else (tag (p.2 i)).succ
  have he : Measurable e := (measurable_of_finite make).comp (hZ.prodMk hF)
  let X (x : Block d) := (Z x,e x)
  let S := {x : Block d | ∀ i, x i ∈ K}
  have ha : ∀ᵐ x ∂ν, x ∈ S := by
    have hh : ∀ᵐ x ∂μ, x ∈ K := mem_ae_iff.mpr hμ
    exact ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin d => μ) i).quasiMeasurePreserving.ae hh
  have uniq (x y : Block d) (hx : x ∈ S) (hy : y ∈ S) (h : X x = X y) : F x = F y := by
    have hz : Z x = Z y := congrArg Prod.fst h
    have hc : C x = C y := congrArg Prod.fst hz
    funext i
    have hpar : a (F x i) = a (F y i) :=
      (partition_ancestor_on_support T l m (hx i)).trans ((congrFun hc i).trans
        (partition_ancestor_on_support T l m (hy i)).symm)
    have ht : e x i = e y i := congrFun (congrArg Prod.snd h) i
    unfold e at ht
    rw [hz] at ht
    split at ht <;> split at ht
    · exact (by assumption : read (Z y) i = F x i).symm.trans (by assumption)
    · exact ((Fin.succ_ne_zero _) ht.symm).elim
    · exact ((Fin.succ_ne_zero _) ht).elim
    · exact hinj _ _ hpar (Fin.succ_injective _ ht)
  let recover (z : P × (Fin d → Fin (k+1))) :=
    if h : ∃ y ∈ S, X y = z then F (Classical.choose h) else F 0
  have hrec : ∀ᵐ x ∂ν, recover (X x) = F x := by
    filter_upwards [ha] with x hx
    have h : ∃ y ∈ S, X y = X x := ⟨x,hx,rfl⟩
    rw [show recover (X x) = F (Classical.choose h) from dite_eq_left h]
    exact uniq _ _ (Classical.choose_spec h).1 hx (Classical.choose_spec h).2
  let p := errorFraction ν e
  obtain ⟨hp,hp',hc⟩ := correction_entropy (μ := ν) hd (Nat.pow_pos T.branching_pos) he
  have heq : labelRisk T (j := l+m) μ (fun x => read (C x,wire x)) = p := by
    unfold labelRisk p errorFraction
    congr 1
    apply sum_congr rfl
    intro i _
    congr 1
    ext x
    simp [e,Z,F,wordLabel,ne_eq]
  unfold C at heq
  simp only [heq]
  refine ⟨hp,hp',?_⟩
  have hle := (entropy_map (hZ.prodMk he) recover hrec).trans
    ((entropy_joint hZ he).trans (add_le_add (entropy_add_bound hC hw) hc))
  change entropy ν F ≤ entropy ν C + Real.log (Fintype.card (Digits Q b)) +
    d * (binaryEntropy p * Real.log 2 + p * Real.log (T.branching^m : ℕ)) at hle
  unfold F C ν scalarBlock at hle
  rw [entropy_iid (T.measurable_label _) _,entropy_iid (T.measurable_label _) _,
    digits_card,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at hle
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  change windowEntropy T μ l m ≤ (b : ℝ)/d * Real.logb 2 Q + binaryEntropy p +
    p * m * Real.logb 2 T.branching
  unfold windowEntropy partitionEntropy shannonBits Real.logb
  unfold entropy at hle
  field_simp
  linarith

#print axioms Network.Source.link_fano
end Network.Source
