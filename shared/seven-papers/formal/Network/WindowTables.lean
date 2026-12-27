import Network.TypicalWords
import Mathlib.Algebra.Group.Fin.Basic

namespace Network

open MeasureTheory Finset

theorem choose_translation {Ω A : Type} [MeasurableSpace Ω] [Fintype A] [AddCommGroup A]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (X : Ω → A)
    (hm : ∀ a, MeasurableSet (X ⁻¹' {a})) (bad : Finset A) :
    ∃ z : A, ν.real {x | X x + z ∈ bad} ≤ (bad.card : ℝ) / Fintype.card A := by
  classical
  let W (a : A) := ν.real (X ⁻¹' {a})
  have hsum : ∑ a, W a = 1 := by
    simpa only [W, coe_univ, Set.preimage_univ, probReal_univ] using
      (sum_measureReal_preimage_singleton (μ := ν) univ (fun a _ => hm a))
  have hall : ∑ z : A, ν.real {x | X x + z ∈ bad} ≤ bad.card := by
    calc
      _ ≤ ∑ z : A, ∑ a ∈ bad, W (a-z) := by
        apply sum_le_sum
        intro z _
        have hh : {x | X x + z ∈ bad} ⊆ ⋃ a ∈ bad, X ⁻¹' {a-z} := by
          intro x hx
          exact Set.mem_iUnion.mpr ⟨X x + z, Set.mem_iUnion.mpr ⟨hx, by simp⟩⟩
        exact (measureReal_mono hh (measure_ne_top ν _)).trans (measureReal_biUnion_finset_le bad _)
      _ = _ := by
        rw [sum_comm]
        have h (a : A) : ∑ z : A, W (a-z) = 1 :=
          ((Equiv.subLeft a).sum_comp W).trans hsum
        simp [h]
  by_contra! hn
  have hlt := sum_lt_sum_of_nonempty univ_nonempty fun z _ => hn z
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast
    (Fintype.card_ne_zero : Fintype.card A ≠ 0))] at hlt
  exact (not_lt_of_ge hall) hlt

variable {s n : ℕ} {a d : Fin s → ℕ} {b : Fin n → ℕ} (G : Topology s n)
    (f : Discrete G d b 2 2) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {K : Set ℝ} (T : SeparatedPartitions K)

/-- A local input table at one depth, with one binary message per source
    group and an exceptional set measured on the true product distribution. -/
def ChunkCode (μ : Measure ℝ) (a : Fin s → ℕ) (l : ℕ) (ε : ℝ)
    (prev : Fin s → Source a → Source a → Prop)
    (e : ∀ i, (Fin (a i) → Fin (T.size l)) → Digits 2 (d i)) (bad : Set (Source a)) : Prop :=
  MeasurableSet bad ∧ (iidSource μ a).real bad ≤ ε ∧
    (∀ x, x ∉ bad → BinarySuccess G f (fun i => e i (wordLabel (T.label l) (x i)))) ∧
    (∀ i x y, Supported K x → Supported K y → x ∉ bad → y ∉ bad → prev i x y →
      e i (wordLabel (T.label l) (x i)) = e i (wordLabel (T.label l) (y i)) →
      wordLabel (T.label l) (x i) = wordLabel (T.label l) (y i))

theorem chunk_translate (l : ℕ) (ε : ℝ) (prev : Fin s → Source a → Source a → Prop)
    (e : ∀ i, (Fin (a i) → Fin (T.size l)) → Digits 2 (d i)) (bad : Set (Source a))
    (hmeas : MeasurableSet bad) (hbad : (iidSource μ a).real bad ≤ ε)
    (he : ∀ i x y, Supported K x → Supported K y → x ∉ bad → y ∉ bad → prev i x y →
      e i (wordLabel (T.label l) (x i)) = e i (wordLabel (T.label l) (y i)) →
      wordLabel (T.label l) (x i) = wordLabel (T.label l) (y i)) :
    ∃ e' bad', ChunkCode G f T μ a l (ε + binaryBlockError G f) prev e' bad' := by
  classical
  let X (x : Source a) : BinarySources d := fun i => e i (wordLabel (T.label l) (x i))
  let B := univ.filter fun z : BinarySources d => ¬BinarySuccess G f z
  have hm : Measurable X := Measurable.of_eval fun i =>
    (measurable_of_finite (e i)).comp
      ((measurable_wordLabel (T.measurable_label l)).comp (measurable_pi_apply i))
  obtain ⟨z,hz⟩ := choose_translation (iidSource μ a) X
    (fun y => hm (measurableSet_singleton y)) B
  let fail := {x | X x + z ∈ B}
  have hm' : MeasurableSet fail :=
    hm (Set.toFinite {y | y + z ∈ B}).measurableSet
  refine ⟨fun i w => e i w + z i, bad ∪ fail, hmeas.union hm',
    (measureReal_union_le _ _).trans (add_le_add hbad hz), ?_, ?_⟩
  · intro x hx
    change BinarySuccess G f (X x + z)
    exact not_not.mp fun h => hx (Or.inr (mem_filter.mpr ⟨mem_univ _,h⟩))
  · intro i x y hx hy hxb hyb hp h
    exact he i x y hx hy (fun h => hxb (Or.inl h)) (fun h => hyb (Or.inl h)) hp
      (add_right_cancel h)

noncomputable def chunkRisk (T : SeparatedPartitions K) (m : ℕ) (δ : ℝ) (a : Fin s → ℕ) :=
  ∑ i, (4 : ℝ) * (T.branching ^ m : ℕ) / ((a i : ℝ) * δ^2)

theorem chunkRisk_nonneg (m : ℕ) (δ : ℝ) (a : Fin s → ℕ) :
    0 ≤ chunkRisk T m δ a := sum_nonneg fun _ _ => by positivity

def sameParent (l : ℕ) (i : Fin s) (x y : Source a) : Prop :=
  wordLabel (T.label l) (x i) = wordLabel (T.label l) (y i)

theorem ancestor_mass (hμ : μ Kᶜ = 0) (l m : ℕ) :
    marginalMass (atomMass μ (T.label (l+m))) (partitionAncestor T l m) =
      atomMass μ (T.label l) := by
  funext j
  rw [marginalMass]
  simp only [atomMass, ← ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)]
  rw [sum_measure_preimage_singleton _ (fun i _ => T.measurable_label (l+m)
    (measurableSet_singleton i))]
  congr 1
  apply measure_congr
  have ha : ∀ᵐ x ∂μ, x ∈ K := mem_ae_iff.mpr hμ
  filter_upwards [ha] with x hx
  change T.label (l+m) x ∈ fiberFinset (partitionAncestor T l m) j ↔ T.label l x = j
  rw [mem_fiberFinset, partition_ancestor_on_support T l m hx]

set_option maxHeartbeats 1200000 in
/-- The true law selects one deterministic translation at each depth. The table
    depends only on the group's own fine labels, and is injective on good
    words within each true coarse context. -/
theorem window_table (hμ : μ Kᶜ = 0) (l m : ℕ) {δ r : ℝ} (hδ : 0 < δ)
    (hr : windowEntropy T μ l m * Real.log 2 + δ ≤ r)
    (hbudget : ∀ i, Real.exp (a i * r) ≤ (2 : ℝ)^(d i)) :
    ∃ e bad, ChunkCode G f T μ a (l+m) (chunkRisk T m δ a + binaryBlockError G f)
      (sameParent T l) e bad := by
  classical
  let L := T.label (l+m)
  let p := atomMass μ L
  let P := partitionAncestor T l m
  have hr' : shannon p - shannon (marginalMass p P) + δ ≤ r := by
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    dsimp only [p,L,P]
    rw [ancestor_mass T hμ]
    simpa only [windowEntropy, partitionEntropy, shannonBits, ← sub_div, div_mul_cancel₀ _ hl] using hr
  choose e he using fun i => pack_typical_fibers p P (atomMass_nonneg _ _) (hbudget i)
  let fail (i : Fin s) := {z : Block (a i) | ¬TypicalChild p P r (wordLabel L z)}
  have hm (i : Fin s) : MeasurableSet (fail i) :=
    (measurable_wordLabel (d := a i) (T.measurable_label (l+m)))
      (Set.toFinite {w | ¬TypicalChild p P r w}).measurableSet
  let bad (i : Fin s) : Set (Source a) := Function.eval i ⁻¹' fail i
  have hfail (i : Fin s) : (iidSource μ a).real (bad i) ≤
      (4 : ℝ) * (T.branching^m : ℕ) / ((a i : ℝ) * δ^2) := by
    rw [show (iidSource μ a).real (bad i) = (Measure.pi (fun _ : Fin (a i) => μ)).real (fail i)
      from (measurePreserving_eval (fun j => Measure.pi (fun _ : Fin (a j) => μ)) i).measureReal_preimage
        (hm i).nullMeasurableSet]
    rcases (Nat.eq_zero_or_pos (a i)) with hi | hi
    · have hempty : fail i = ∅ := by
        ext z
        have : IsEmpty (Fin (a i)) := by rw [hi]; infer_instance
        simp [fail, TypicalChild, wordMass, hi]
      rw [hempty, measureReal_empty]
      positivity
    · exact atypical_bound (T.measurable_label _) P (partition_ancestor_branch_bound T l m) hδ hi hr'
  refine chunk_translate G f T (l+m) _ _ e (⋃ i, bad i)
    (MeasurableSet.iUnion fun i => (measurable_pi_apply i) (hm i))
    ((measureReal_iUnion_fintype_le bad).trans (sum_le_sum fun i _ => hfail i)) ?_
  intro i x y hx hy hxb hyb hprev h
  have hpx : TypicalChild p P r (wordLabel L (x i)) :=
    not_not.mp (fun hh => hxb (Set.mem_iUnion.mpr ⟨i,hh⟩))
  have hpy : TypicalChild p P r (wordLabel L (y i)) :=
    not_not.mp (fun hh => hyb (Set.mem_iUnion.mpr ⟨i,hh⟩))
  apply he i _ _ hpx hpy _ h
  funext k
  exact (partition_ancestor_on_support T l m (hx i k)).trans
    ((congrFun hprev k).trans (partition_ancestor_on_support T l m (hy i k)).symm)

#print axioms Network.choose_translation
#print axioms Network.chunk_translate
#print axioms Network.window_table

end Network
