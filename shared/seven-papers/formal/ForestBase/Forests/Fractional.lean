import Forests.Ears
import Forests.Incidence
import Forests.Split
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Journal.Forests

open LabelledGraph BigOperators

variable {V W E I : Type}

noncomputable def coverWeight (s : Finset E) (w : ℝ) (e : E) : ℝ :=
  @ite ℝ (e ∈ s) (Classical.propDecidable _) w 0

/-- A finite list of weighted common forests, indexed by a finite type.
Repeated forests can be aggregated by adding their weights. -/
structure FractionalCover (G : LabelledGraph V E) (H : LabelledGraph W E) (I : Type) [Fintype I] where
  labels : I → Finset E
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  forest : ∀ i, G.CommonForest H (· ∈ labels i)
  covers : ∀ e, ∑ i, coverWeight (labels i) (weight i) e ≥ 1

def FractionalCover.cost {G : LabelledGraph V E} {H : LabelledGraph W E} [Fintype I]
    (C : FractionalCover G H I) : ℝ := ∑ i, C.weight i

def FractionalFeasible (G : LabelledGraph V E) (H : LabelledGraph W E) (cost : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (C : FractionalCover G H I), C.cost = cost

/-- The minimum over all nonnegative real weighted common forest covers is attained. -/
def FractionalExact (G : LabelledGraph V E) (H : LabelledGraph W E) (cost : ℝ) : Prop :=
  FractionalFeasible G H cost ∧ ∀ c, FractionalFeasible G H c → cost ≤ c

theorem FractionalCover.card_le_mul_cost [Fintype E] [Fintype I]
    {G : LabelledGraph V E} {H : LabelledGraph W E} (C : FractionalCover G H I) (r : Nat)
    (hr : ∀ i, (C.labels i).card ≤ r) : (Fintype.card E : ℝ) ≤ r * C.cost := by
  classical
  calc
    (Fintype.card E : ℝ) = ∑ _ : E, (1 : ℝ) := by simp
    _ ≤ ∑ e : E, ∑ i, coverWeight (C.labels i) (C.weight i) e :=
      Finset.sum_le_sum fun e _ => C.covers e
    _ = ∑ i, (C.labels i).card * C.weight i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      calc
        ∑ e : E, coverWeight (C.labels i) (C.weight i) e =
            ∑ e ∈ C.labels i, coverWeight (C.labels i) (C.weight i) e :=
          (Finset.sum_subset (Finset.subset_univ _) (fun e _ hn => by simp [coverWeight, hn])).symm
        _ = ∑ _ ∈ C.labels i, C.weight i := Finset.sum_congr rfl (fun e he => by simp [coverWeight, he])
        _ = _ := by simp
    _ ≤ ∑ i, (r : ℝ) * C.weight i := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hr i) (C.nonneg i)
    _ = r * C.cost := by simp [FractionalCover.cost, Finset.mul_sum]

open scoped Classical in
theorem feasible_of_uniform [Fintype E] [Fintype I]
    {G : LabelledGraph V E} {H : LabelledGraph W E} (sets : I → E → Prop)
    (hforest : ∀ i, G.CommonForest H (sets i)) (d : Nat) (hd : 0 < d)
    (hedges : ∀ e, ∑ i, (if sets i e then 1 else 0 : Nat) = d) :
    FractionalFeasible G H (Fintype.card I / (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let C : FractionalCover G H I := {
    labels := fun i => Finset.univ.filter (sets i)
    weight := fun _ => 1 / d
    nonneg := fun _ => by positivity
    forest := fun i => commonForest_mono (hforest i) (by simp)
    covers := by
      intro e
      simp only [coverWeight, Finset.mem_filter, Finset.mem_univ, true_and]
      have hreal : (∑ i, (if sets i e then 1 else 0 : ℝ)) = d := by
        exact_mod_cast hedges e
      have hEq : (∑ i, if sets i e then (1 : ℝ) / d else 0) = 1 := calc
        (∑ i, if sets i e then (1 : ℝ) / d else 0) = (∑ i, (if sets i e then 1 else 0 : ℝ)) / d := by
          rw [show (∑ i, (if sets i e then 1 else 0 : ℝ)) / d =
              ∑ i, (if sets i e then 1 else 0 : ℝ) / d by simp only [div_eq_mul_inv, Finset.sum_mul]]
          exact Finset.sum_congr rfl (fun i _ => by split <;> simp_all)
        _ = 1 := by rw [hreal, div_self hd'.ne']
      exact hEq.ge }
  exact ⟨I, inferInstance, C, by simp [C, FractionalCover.cost, div_eq_mul_inv]⟩

section Ears

variable {G : LabelledGraph V E} {H : LabelledGraph W E} {g : Fin 2 → V} {h : Fin 2 → W}
variable [Fintype E]

private noncomputable def glueLabels (s : Finset E) (omitted : Fin 2 × Bool) : Finset (EarLabel E) :=
  open scoped Classical in (Finset.univ.filter fun e => match e with
    | .inl (.inl e') | .inl (.inr e') => e' ∈ s
    | .inr p => p ≠ omitted)

private theorem mem_glueLabels_left (s : Finset E) (o : Fin 2 × Bool) (e : E) :
    leftLabel e ∈ glueLabels s o ↔ e ∈ s := by simp [glueLabels, leftLabel]

private theorem mem_glueLabels_right (s : Finset E) (o : Fin 2 × Bool) (e : E) :
    rightLabel e ∈ glueLabels s o ↔ e ∈ s := by simp [glueLabels, rightLabel]

private theorem mem_glueLabels_ear (s : Finset E) (o : Fin 2 × Bool) (i : Fin 2) (b : Bool) :
    earLabel i b ∈ glueLabels s o ↔ (i, b) ≠ o := by simp [glueLabels, earLabel]

noncomputable def FractionalCover.restrictLeft [Fintype I]
    (C : FractionalCover (glue G H g h) (glue H G h g) I) : FractionalCover G H I where
  labels i := open scoped Classical in Finset.univ.filter fun e => leftLabel e ∈ C.labels i
  weight := C.weight
  nonneg := C.nonneg
  forest i := commonForest_mono ⟨glue_forest_left (C.forest i).1, glue_forest_left (C.forest i).2⟩
    (by simp)
  covers e := by
    have transport (i : I) : coverWeight (open scoped Classical in
        Finset.univ.filter fun e => leftLabel e ∈ C.labels i) (C.weight i) e =
        coverWeight (C.labels i) (C.weight i) (leftLabel e) := by
      by_cases he : leftLabel e ∈ C.labels i <;> simp [coverWeight, Finset.mem_filter, he]
    simp_rw [transport]
    exact C.covers (leftLabel e)

theorem FractionalCover.restrictLeft_cost [Fintype I]
    (C : FractionalCover (glue G H g h) (glue H G h g) I) : C.restrictLeft.cost = C.cost := rfl

private theorem four_mul_quarter (w : ℝ) : 4 * (w / 4) = w := by ring

noncomputable def FractionalCover.glueFour [Fintype I] (C : FractionalCover G H I)
    (hcost : (4 : ℝ) / 3 ≤ C.cost) :
    FractionalCover (glue G H g h) (glue H G h g) (I × (Fin 2 × Bool)) where
  labels i := glueLabels (C.labels i.1) i.2
  weight i := C.weight i.1 / 4
  nonneg := fun i => div_nonneg (C.nonneg i.1) (by norm_num)
  forest := by
    rintro ⟨a, i, b⟩
    have hl {K : LabelledGraph V E} (hf : K.Forest (· ∈ C.labels a)) :
        K.Forest (fun e => leftLabel e ∈ glueLabels (C.labels a) (i, b)) :=
      forest_mono hf (fun e => (mem_glueLabels_left _ _ e).mp)
    have hr {K : LabelledGraph W E} (hf : K.Forest (· ∈ C.labels a)) :
        K.Forest (fun e => rightLabel e ∈ glueLabels (C.labels a) (i, b)) :=
      forest_mono hf (fun e => (mem_glueLabels_right _ _ e).mp)
    have hwl {K : LabelledGraph W E} (hf : K.Forest (· ∈ C.labels a)) :
        K.Forest (fun e => leftLabel e ∈ glueLabels (C.labels a) (i, b)) :=
      forest_mono hf (fun e => (mem_glueLabels_left _ _ e).mp)
    have hvr {K : LabelledGraph V E} (hf : K.Forest (· ∈ C.labels a)) :
        K.Forest (fun e => rightLabel e ∈ glueLabels (C.labels a) (i, b)) :=
      forest_mono hf (fun e => (mem_glueLabels_right _ _ e).mp)
    have hm : ∃ j b', ¬ earLabel j b' ∈ glueLabels (C.labels a) (i, b) :=
      ⟨i, b, by simp [mem_glueLabels_ear]⟩
    exact ⟨glue_forest (hl (C.forest a).1) (hr (C.forest a).2) hm,
      glue_forest (hwl (C.forest a).2) (hvr (C.forest a).1) hm⟩
  covers := by
    classical
    have old (e : E) (f : EarLabel E)
        (hm : ∀ a o, f ∈ glueLabels (C.labels a) o ↔ e ∈ C.labels a) :
        1 ≤ ∑ a : I × (Fin 2 × Bool), coverWeight (glueLabels (C.labels a.1) a.2) (C.weight a.1 / 4) f := by
      rw [Fintype.sum_prod_type]
      have heq (a : I) : (∑ o : Fin 2 × Bool, coverWeight (glueLabels (C.labels a) o) (C.weight a / 4) f) =
          coverWeight (C.labels a) (C.weight a) e := by
        by_cases hx : e ∈ C.labels a
        · have hh (o : Fin 2 × Bool) := (hm a o).mpr hx
          simp [coverWeight, hh, hx, Fintype.card_prod, nsmul_eq_mul, four_mul_quarter]
        · have hh (o : Fin 2 × Bool) : f ∉ glueLabels (C.labels a) o := fun hu => hx ((hm a o).mp hu)
          simp [coverWeight, hh, hx]
      simp_rw [heq]
      exact C.covers e
    rintro ((e | e) | ⟨i, b⟩)
    · exact old e (leftLabel e) (fun _ _ => mem_glueLabels_left _ _ _)
    · exact old e (rightLabel e) (fun _ _ => mem_glueLabels_right _ _ _)
    · change 1 ≤ ∑ a : I × (Fin 2 × Bool), coverWeight (glueLabels (C.labels a.1) a.2) (C.weight a.1 / 4) (earLabel i b)
      rw [Fintype.sum_prod_type]
      simp only [coverWeight, mem_glueLabels_ear]
      have ear_sum (w : ℝ) : ∑ p : Fin 2 × Bool, (if (i, b) ≠ p then w / 4 else 0) = 3 * (w / 4) := by
        rw [← Finset.sum_filter]
        have hset : Finset.univ.filter (fun p : Fin 2 × Bool => (i, b) ≠ p) =
            Finset.univ.erase (i, b) := by ext p; simp [ne_comm]
        simp [hset, Finset.card_erase_of_mem, nsmul_eq_mul, Fintype.card_prod]
      simp_rw [ear_sum, ← mul_div_assoc, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ (by norm_num)).mpr (by unfold FractionalCover.cost at hcost; linarith)

theorem FractionalCover.glueFour_cost [Fintype I] (C : FractionalCover G H I) (hc : (4 : ℝ) / 3 ≤ C.cost) :
    (C.glueFour (g := g) (h := h) hc).cost = C.cost := by
  simp [FractionalCover.cost, FractionalCover.glueFour, Fintype.sum_prod_type, Fintype.card_prod, nsmul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem glue_fractionalExact (β : ℝ) (hβ : (4 : ℝ) / 3 ≤ β) (hf : FractionalExact G H β) :
    FractionalExact (glue G H g h) (glue H G h g) β := by
  constructor
  · obtain ⟨I, hI, C, hC⟩ := hf.1
    let C' := C.glueFour (g := g) (h := h) (by rwa [hC])
    exact ⟨_, inferInstance, C', (C.glueFour_cost _).trans hC⟩
  · rintro c ⟨I, hI, C, hC⟩
    exact hf.2 c ⟨I, hI, C.restrictLeft, hC⟩

end Ears

noncomputable def splitValue (k t : Nat) : ℝ := (3 * k * t : Nat) / (3 * t + k - 1 : Nat)

theorem card_splitLabel (k t : Nat) : Fintype.card (SplitLabel k t) = 3 * k * t := by
  simp [Fintype.card_prod, Nat.mul_left_comm, Nat.mul_comm]

theorem split_forest_card_le (hk : 2 ≤ k) {K : LabelledGraph (SplitVertex k t) (SplitLabel k t)}
    {s : Finset (SplitLabel k t)} (hf : K.Forest (· ∈ s)) : s.card ≤ 3 * t + k - 1 := by
  have hcard := forest_card_lt_vertices s hf (Sum.inl ⟨0, by omega⟩)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
  omega

theorem split_fractional_lower (hk : 2 ≤ k) {c : ℝ}
    (hc : FractionalFeasible (splitG k t) (splitH k t) c) : splitValue k t ≤ c := by
  obtain ⟨I, hI, C, hC⟩ := hc
  have hcard := C.card_le_mul_cost (3 * t + k - 1) (fun i => split_forest_card_le hk (C.forest i).1)
  have hpos : (0 : ℝ) < (3 * t + k - 1 : Nat) := by exact_mod_cast (show 0 < 3 * t + k - 1 by omega)
  rw [card_splitLabel, hC] at hcard
  exact (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using hcard)

open scoped Classical in
theorem split_fractionalExact_of_uniform (hk : 2 ≤ k)
    (hu : ∃ s : (Fin t × Fin 3 × Fin (2 * k)) → SplitLabel k t → Prop,
      (∀ x, (splitG k t).CommonForest (splitH k t) (s x)) ∧
      ∀ e, ∑ x, (if s x e then 1 else 0 : Nat) = 2 * (3 * t + k - 1)) :
    FractionalExact (splitG k t) (splitH k t) (splitValue k t) := by
  refine ⟨?_, fun c hc => split_fractional_lower hk hc⟩
  obtain ⟨s, hs, hm⟩ := hu
  have hpos : 0 < 3 * t + k - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2)
    (hk.trans (Nat.le_add_left k (3 * t))))
  have h := feasible_of_uniform s hs _ (Nat.mul_pos (by decide : 0 < 2) hpos) hm
  have hcard : Fintype.card (Fin t × Fin 3 × Fin (2 * k)) = 2 * (3 * k * t) := by
    simp [Fintype.card_prod, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hcard] at h
  have hscale : ((2 * (3 * k * t) : Nat) : ℝ) / ((2 * (3 * t + k - 1) : Nat) : ℝ) =
      splitValue k t := by
    simp only [splitValue, Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact hscale ▸ h

end Journal.Forests
