import Network.SourcePartitions

namespace Network
open Finset MeasureTheory
open scoped ENNReal

namespace Source

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Fintype X] [Fintype Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def entropy (μ : Measure Ω) (f : Ω → X) := shannon (atomMass μ f)

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y] in
theorem atom_map [DecidableEq Y] {f : Ω → X} (hf : Measurable f)
    {g : Ω → Y} (k : X → Y) (hk : ∀ᵐ x ∂μ, k (f x) = g x) :
    marginalMass (atomMass μ f) k = atomMass μ g := by
  funext i
  rw [marginalMass]
  simp only [atomMass, ← ENNReal.toReal_sum (fun a _ => measure_ne_top μ _)]
  rw [sum_measure_preimage_singleton _ (fun i _ => hf (measurableSet_singleton i))]
  congr 1
  apply measure_congr
  filter_upwards [hk] with x hx
  change (f x ∈ fiberFinset k i) ↔ (g x = i)
  simp [hx]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem entropy_map {f : Ω → X} (hf : Measurable f)
    {g : Ω → Y} (k : X → Y) (hk : ∀ᵐ x ∂μ, k (f x) = g x) :
    entropy μ g ≤ entropy μ f := by
  classical
  unfold entropy
  rw [← atom_map hf k hk, shannon_chain_rule _ k (atomMass_nonneg _ _)]
  apply le_add_of_nonneg_right
  exact sum_nonneg fun i _ => mul_nonneg (marginalMass_nonneg _ _ (atomMass_nonneg _ _) _)
    (fiberEntropy_bounds _ k (atomMass_nonneg μ f) (Fintype.card X + 1) (Nat.succ_pos _)
      (fun _ => (card_le_univ _).trans (Nat.le_succ _)) i).1

theorem entropy_bound {f : Ω → X} (hf : Measurable f) :
    entropy μ f ≤ Real.log (Fintype.card X) := by
  simpa only [card_univ,entropy,shannon] using negMulLog_sum_le_log_card univ _
    (fun i _ => atomMass_nonneg μ f i) (atomMass_sum μ hf)

theorem entropy_eq {f : Ω → X} {g : Ω → Y} (hf : Measurable f) (hg : Measurable g)
    (k : X ≃ Y) (hk : ∀ᵐ x ∂μ, k (f x) = g x) :
    entropy μ f = entropy μ g :=
  le_antisymm (entropy_map hg k.symm (hk.mono fun _ h => by rw [← h,k.symm_apply_apply]))
    (entropy_map hf k hk)

theorem entropy_add_bound {f : Ω → X} (hf : Measurable f) {g : Ω → Y} (hg : Measurable g) :
    entropy μ (fun x => (f x, g x)) ≤ entropy μ f + Real.log (Fintype.card Y) := by
  classical
  let a := fun x => (f x,g x)
  have ha : Measurable a := hf.prodMk hg
  have hc : 0 < Fintype.card Y := by
    by_contra! h
    have he := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    exact he.false (g ((Filter.Eventually.of_forall (fun _ : Ω => trivial) : ∀ᵐ _ ∂μ, True).exists.choose))
  have hcard (i : X) : (fiberFinset (Prod.fst : X × Y → X) i).card ≤ Fintype.card Y := by
    let u := fiberFinset (Prod.fst : X × Y → X) i
    have hi : Function.Injective (fun a : ↥u => a.val.2) := by
      intro a b h
      exact Subtype.ext (Prod.ext (((mem_fiberFinset _ _ _).mp a.property).trans
        ((mem_fiberFinset _ _ _).mp b.property).symm) h)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hi
  have hm : marginalMass (atomMass μ a) Prod.fst = atomMass μ f :=
    atom_map ha _ (Filter.Eventually.of_forall fun _ => rfl)
  change shannon (atomMass μ a) ≤ shannon (atomMass μ f) + _
  rw [shannon_chain_rule _ Prod.fst (atomMass_nonneg _ _), hm]
  apply add_le_add_right
  calc
    _ ≤ ∑ i, atomMass μ f i * Real.log (Fintype.card Y) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (fiberEntropy_bounds _ _ (atomMass_nonneg μ a) _ hc hcard i).2 (atomMass_nonneg _ _ _)
    _ = _ := by rw [← sum_mul,atomMass_sum μ hf,one_mul]

/-- Only labels actually observed on the full-measure set are counted. -/
theorem entropy_overlap {S : Set Ω} (hS : ∀ᵐ x ∂μ, x ∈ S)
    {f : Ω → X} (hf : Measurable f) {g : Ω → Y} (hg : Measurable g)
    {B : ℝ} (hb : 1 ≤ B)
    (hc : ∀ i, ∃ U : Finset X, (U.card : ℝ) ≤ B ∧ ∀ x ∈ S, g x = i → f x ∈ U) :
    entropy μ f ≤ entropy μ g + Real.log B := by
  classical
  choose U hu h using hc
  let b := ⌊B⌋₊
  have hpos : 0 < b := Nat.floor_pos.mpr hb
  let : NeZero b := ⟨hpos.ne'⟩
  let e (i : Y) : ↥(U i) ↪ Fin b := (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_coe,Fintype.card_fin]; exact Nat.le_floor (hu i))).some
  let z (i : Y) (j : X) : Fin b := if h : j ∈ U i then e i ⟨j,h⟩ else 0
  let r (p : Y × Fin b) : X := if hh : ∃ j, (j ∈ U p.1 ∧ z p.1 j = p.2)
    then Classical.choose hh else f ((Filter.Eventually.of_forall (fun _ : Ω => trivial) : ∀ᵐ _ ∂μ, True).exists.choose)
  let w := fun x => z (g x) (f x)
  have hw : Measurable w := (measurable_of_finite (fun p : Y × X => z p.1 p.2)).comp
    (hg.prodMk hf)
  have hr : ∀ᵐ x ∂μ, r (g x,w x) = f x := by
    filter_upwards [hS] with x hx
    have he : ∃ j, j ∈ U (g x) ∧ z (g x) j = w x := ⟨f x,h _ x hx rfl,rfl⟩
    simp only [r,dite_eq_left he]
    have ha := (Classical.choose_spec he).1
    have hz := (Classical.choose_spec he).2
    have ha' : z (g x) (Classical.choose he) = e (g x) ⟨_,ha⟩ := dite_eq_left ha
    have hb' : w x = e (g x) ⟨_,h _ x hx rfl⟩ := dite_eq_left (h _ x hx rfl)
    exact congrArg Subtype.val ((e _).injective (ha'.symm.trans (hz.trans hb')))
  refine (entropy_map (hg.prodMk hw) r hr).trans ((entropy_add_bound hg hw).trans ?_)
  rw [Fintype.card_fin]
  exact add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.floor_le
    (zero_le_one.trans hb))) _

end Source

#print axioms Network.Source.entropy_overlap

end Network
