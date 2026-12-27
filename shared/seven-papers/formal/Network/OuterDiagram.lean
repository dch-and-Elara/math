import Network.OuterBooks

namespace Network

open MeasureTheory Finset
open scoped ENNReal

variable {s n l m Q : ℕ} {K : Set ℝ} (T : SeparatedPartitions K)
    (G : Topology s n) {D A : Fin s → ℕ} {b c : Fin n → ℕ}

set_option maxHeartbeats 1200000 in
/-- Run the quantized DAG with independently selected source codebooks.
    Only wire labels are recoded. At a sink the outer decoder acts on the
    label vector actually produced by that sink. -/
theorem recode_label_diagram [NeZero Q] {P : ℕ} (F : LabelDiagram G D b P Q)
    (E : ∀ i, Digits 2 (A i) → Block (D i))
    (read : ∀ i, Digits P (D i) → Digits 2 (A i))
    (hw : ∀ v, G.demand v = none → Q^b v ≤ 2^c v) :
    ∃ g : Discrete G A c 2 2, ∀ x : BinarySources A, ∀ v : DemandGate G,
      demandLabels G (demandGroup_spec G v) (run G g x v) =
        read (demandGroup G v) (demandLabels G (demandGroup_spec G v)
          (run G F (fun i => E i (x i)) v)) := by
  classical
  have hW (v : Fin n) (h : G.demand v = none) : Nonempty (Digits Q (b v) ↪ Digits 2 (c v)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [digits_card] using hw v h)
  let wireEnc (v : Fin n) (h : G.demand v = none) :
      DiscreteValue G D b P Q v ↪ DiscreteValue G A c 2 2 v :=
    (wireLabels G h).toEmbedding.trans ((hW v h).some.trans (wireLabels G h).symm.toEmbedding)
  let wireDec (v : Fin n) (h : G.demand v = none) (z : DiscreteValue G A c 2 2 v) :
      DiscreteValue G D b P Q v :=
    (wireLabels G h).symm (Function.invFun (hW v h).some (wireLabels G h z))
  have hl (v : Fin n) (h : G.demand v = none) (z : DiscreteValue G D b P Q v) :
      wireDec v h (wireEnc v h z) = z := by
    simp only [wireDec, wireEnc, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.apply_symm_apply]
    have hh := Function.leftInverse_invFun (hW v h).some.injective
      (wireLabels G (p := P) (q := Q) h z)
    exact (congrArg (wireLabels G h).symm hh).trans (Equiv.symm_apply_apply _ _)
  let sink (v : Fin n) (i : Fin s) (hi : G.demand v = some i) (z : DiscreteValue G D b P Q v) :
      DiscreteValue G A c 2 2 v :=
    (demandLabels G hi).symm (read i (demandLabels G hi z))
  let enc (v : Fin n) (z : DiscreteValue G D b P Q v) : DiscreteValue G A c 2 2 v :=
    if h : G.demand v = none then wireEnc v h z else
      sink v _ (Classical.choose_spec (Option.ne_none_iff_exists'.mp h)) z
  have henc (v : Fin n) {i : Fin s} (hi : G.demand v = some i) (z : DiscreteValue G D b P Q v) :
      enc v z = sink v i hi z := by
    let h : G.demand v ≠ none := by simp [hi]
    have he := Option.some.inj ((Classical.choose_spec (Option.ne_none_iff_exists'.mp h)).symm.trans hi)
    rw [show enc v z = sink v _ (Classical.choose_spec (Option.ne_none_iff_exists'.mp h)) z
      from dite_eq_right h]
    congr
  let g : Discrete G A c 2 2 := fun v inp => enc v
    (F v (fun i => E i (inp.1 i), fun w => wireDec w (G.incomingWire v w w.property) (inp.2 w)))
  refine ⟨g, fun x v => ?_⟩
  let y (i : Fin s) := E i (x i)
  have hrun (v : Fin n) : run G g x v = enc v (run G F y v) := by
    apply run_unique
    intro w
    rw [run_ports G F y w]
    change enc w (F w (ports G w y (run G F y))) =
      enc w (F w (fun j => y j, fun j : G.incoming w =>
        wireDec j (G.incomingWire w j j.property) (enc j (run G F y j))))
    congr 2
    apply Prod.ext
    · rfl
    · funext j
      change run G F y j = wireDec j _ (enc j (run G F y j))
      rw [show enc j (run G F y j) = wireEnc j (G.incomingWire w j j.property) (run G F y j)
        from dite_eq_left (G.incomingWire w j j.property)]
      exact (hl j _ _).symm
  rw [hrun, henc v (demandGroup_spec G v)]
  simp only [sink, Equiv.apply_symm_apply,y]

theorem demand_misses_le (F : LabelDiagram G D b (T.size l) Q)
    (x : Source D) (v : DemandGate G) :
    (↑(∑ i, D i) : ℝ≥0∞)⁻¹ * ENNReal.ofReal
      (misses (demandLabels G (demandGroup_spec G v) (run G F x v))
        (wordLabel (T.label l) (x (demandGroup G v)))) ≤
      normalizedLabelError T G (j := l) F x := by
  unfold normalizedLabelError
  apply mul_le_mul_right
  apply le_trans _ (single_le_sum (fun _ _ => zero_le) (mem_univ v))
  unfold misses
  let e := finCongr (show outputDim G D b v = D (demandGroup G v) from by
    simp [outputDim,demandGroup_spec G v])
  rw [← e.sum_comp, ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> norm_num)]
  apply sum_le_sum
  intro k _
  simp only [wordLabel,demandLabels,Equiv.coe_fn_mk,e,finCongr_apply,Fin.cast_cast,
    Fin.cast_eq_self,wanted,Fin.ext_iff,Fin.val_cast]
  rw [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero, ENNReal.ofReal_one]
  exact le_rfl

theorem outer_failure_bound [NeZero Q] (F : LabelDiagram G D b (T.size (l+m)) Q)
    (E : ∀ i, Digits 2 (A i) → Block (D i)) (he : ∀ i, OuterBook T l m (E i))
    (hw : ∀ v, G.demand v = none → Q^b v ≤ 2^c v)
    {τ : ℝ} (hτ : 0 < τ) (hd : ∀ i, A i ≠ 0 → 0 < D i ∧ τ * (∑ j, D j : ℕ) ≤ D i) :
    ∃ g : Discrete G A c 2 2, ∀ x : BinarySources A, ¬ BinarySuccess G g x →
      ENNReal.ofReal τ ≤ ENNReal.ofReal (2*((T.size (l+m) : ℝ)+1)) *
        normalizedLabelError T G (j := l+m) F (fun i => E i (x i)) := by
  let read (i : Fin s) := outerRead (fun u => wordLabel (T.label (l+m)) (E i u))
  obtain ⟨g,hg⟩ := recode_label_diagram G F E read hw
  refine ⟨g,fun x hx => ?_⟩
  obtain ⟨v,hv⟩ := not_forall.mp hx
  let i := demandGroup G v
  let y : Source D := fun j => E j (x j)
  let z := demandLabels G (demandGroup_spec G v) (run G F y v)
  have hn : read i z ≠ x i := by
    intro h
    apply hv
    apply (demandLabels G (demandGroup_spec G v)).injective
    rw [demandLabels_wanted,hg]
    exact h
  have hi : A i ≠ 0 := by
    intro h
    have : IsEmpty (Fin (A i)) := by rw [h]; infer_instance
    exact hn (Subsingleton.elim _ _)
  let N := ∑ j, D j
  let C := 2*((T.size (l+m) : ℝ)+1)
  have hN : 0 < N := (hd i hi).1.trans_le
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have hmiss := (hd i hi).2.trans (outerRead_miss T (he i) z (x i) hn).le
  have hle := ENNReal.ofReal_le_ofReal hmiss
  rw [ENNReal.ofReal_mul hτ.le, ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity :
    0 ≤ 2*((T.size (l+m) : ℝ)+1))] at hle
  refine le_trans ?_ (mul_le_mul_right (demand_misses_le T G F y v) (ENNReal.ofReal C))
  rw [mul_left_comm, ← ENNReal.mul_le_iff_le_inv (by exact_mod_cast hN.ne') (by finiteness),
    mul_comm _ (ENNReal.ofReal τ)]
  exact hle

#print axioms Network.recode_label_diagram
#print axioms Network.outer_failure_bound

end Network
