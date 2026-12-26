import ExtendEars.Integer
import Forests.Fractional

namespace Journal.ExtendEars

open Forests Forests.LabelledGraph BigOperators

noncomputable section

variable {V W V' W' E I : Type} {m : ℕ}
variable {G : LabelledGraph V E} {H : LabelledGraph W E}
variable {G' : LabelledGraph V' (Label E m)} {H' : LabelledGraph W' (Label E m)}

theorem fractionalFeasible_of_colouring [Fintype E] {c : ℕ} (h : G.Colouring H c) :
    FractionalFeasible G H (c : ℝ) := by
  classical
  obtain ⟨col, hcol⟩ := h
  simpa using feasible_of_uniform (fun i e => col e = i) hcol 1 Nat.one_pos
    (fun e => by simp [eq_comm])

theorem two_le_of_fractionalExact [Fintype E] {c : ℕ} {β : ℝ}
    (hβ : 1 < β) (hc : G.Colouring H c) (hf : FractionalExact G H β) : 2 ≤ c := by
  have hreal : (1 : ℝ) < c := hβ.trans_le (hf.2 _ (fractionalFeasible_of_colouring hc))
  have hnat : 1 < c := by exact_mod_cast hreal
  omega

private theorem sum_div_card (hm : 0 < m) (w : ℝ) :
    (∑ _ : Fin m, w / (m : ℝ)) = w := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm']

private theorem sum_except_one (hm : 2 ≤ m) (o : Fin m) (w : ℝ) :
    (∑ j : Fin m, if o ≠ j then w / (m : ℝ) else 0) = ((m : ℝ) - 1) * (w / (m : ℝ)) := by
  rw [← Finset.sum_filter]
  have hs : Finset.univ.filter (fun j : Fin m => o ≠ j) = Finset.univ.erase o := by
    ext j
    simp [ne_comm]
  rw [hs, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]

variable [Fintype E]

private def liftedLabels (s : Finset E) (o : Fin m) : Finset (Label E m) := by
  classical
  exact Finset.univ.filter fun e => match e with
    | .inl (.inl a) | .inl (.inr a) => a ∈ s
    | .inr j => j ≠ o

private theorem mem_liftedLabels_left (s : Finset E) (o : Fin m) (e : E) :
    leftCopy e ∈ liftedLabels s o ↔ e ∈ s := by simp [liftedLabels, leftCopy]

private theorem mem_liftedLabels_right (s : Finset E) (o : Fin m) (e : E) :
    rightCopy e ∈ liftedLabels s o ↔ e ∈ s := by simp [liftedLabels, rightCopy]

private theorem mem_liftedLabels_new (s : Finset E) (o j : Fin m) :
    Sum.inr j ∈ liftedLabels s o ↔ j ≠ o := by simp [liftedLabels]

/-- Restriction keeps all weights, so it preserves the total cost even if
some selected forests become empty. -/
def ForestExtension.restrictCover [Fintype I] (X : ForestExtension G H G' H')
    (C : FractionalCover G' H' I) : FractionalCover G H I where
  labels i := open scoped Classical in Finset.univ.filter fun e => leftCopy e ∈ C.labels i
  weight := C.weight
  nonneg := C.nonneg
  forest i := commonForest_mono (X.restrict_left (C.forest i)) (by simp)
  covers e := by
    have h (i : I) : coverWeight (open scoped Classical in
        Finset.univ.filter fun e => leftCopy e ∈ C.labels i) (C.weight i) e =
        coverWeight (C.labels i) (C.weight i) (leftCopy e) := by
      by_cases he : leftCopy e ∈ C.labels i <;> simp [coverWeight, he]
    simp_rw [h]
    exact C.covers (leftCopy e)

theorem ForestExtension.restrictCover_cost [Fintype I] (X : ForestExtension G H G' H')
    (C : FractionalCover G' H' I) : (X.restrictCover C).cost = C.cost := rfl

/-- Duplicate each old forest on both sides, then split its weight equally
over the `m` possibilities for the unique omitted new label. -/
def ForestExtension.extendCover [Fintype I] (X : ForestExtension G H G' H') (hm : 2 ≤ m)
    (C : FractionalCover G H I) (hcost : (m : ℝ) / ((m : ℝ) - 1) ≤ C.cost) :
    FractionalCover G' H' (I × Fin m) where
  labels i := liftedLabels (C.labels i.1) i.2
  weight i := C.weight i.1 / (m : ℝ)
  nonneg i := div_nonneg (C.nonneg i.1) (Nat.cast_nonneg m)
  forest := by
    rintro ⟨i, o⟩
    exact X.extend (commonForest_mono (C.forest i) (fun e => (mem_liftedLabels_left _ _ e).1))
      (commonForest_mono (C.forest i) (fun e => (mem_liftedLabels_right _ _ e).1))
      ⟨o, fun ho => (mem_liftedLabels_new _ _ _).1 ho rfl⟩
  covers := by
    classical
    have hm₀ : 0 < m := by omega
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm₀
    have hmR' : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
    have old (e : E) (f : Label E m)
        (h : ∀ i o, f ∈ liftedLabels (C.labels i) o ↔ e ∈ C.labels i) :
        1 ≤ ∑ a : I × Fin m, coverWeight (liftedLabels (C.labels a.1) a.2) (C.weight a.1 / m) f := by
      rw [Fintype.sum_prod_type]
      have heq (i : I) :
          (∑ o : Fin m, coverWeight (liftedLabels (C.labels i) o) (C.weight i / m) f) =
            coverWeight (C.labels i) (C.weight i) e := by
        by_cases he : e ∈ C.labels i
        · have hf (o : Fin m) := (h i o).2 he
          calc
            _ = ∑ _ : Fin m, C.weight i / (m : ℝ) :=
              Finset.sum_congr rfl (fun o _ => by simp [coverWeight, hf o])
            _ = C.weight i := sum_div_card hm₀ (C.weight i)
            _ = _ := by simp [coverWeight, he]
        · have hf (o : Fin m) : f ∉ liftedLabels (C.labels i) o := fun hfo => he ((h i o).1 hfo)
          simp [coverWeight, hf, he]
      simp_rw [heq]
      exact C.covers e
    rintro ((e | e) | j)
    · exact old e (leftCopy e) (fun _ _ => mem_liftedLabels_left _ _ _)
    · exact old e (rightCopy e) (fun _ _ => mem_liftedLabels_right _ _ _)
    · change 1 ≤ ∑ a : I × Fin m,
        coverWeight (liftedLabels (C.labels a.1) a.2) (C.weight a.1 / m) (Sum.inr j)
      rw [Fintype.sum_prod_type]
      simp only [coverWeight, mem_liftedLabels_new, sum_except_one hm]
      rw [← Finset.mul_sum]
      have hsum : (∑ i, C.weight i / (m : ℝ)) = C.cost / (m : ℝ) := by
        simp only [FractionalCover.cost, div_eq_mul_inv, Finset.sum_mul]
      rw [hsum, ← mul_div_assoc, le_div_iff₀ hmR, one_mul]
      have h : (m : ℝ) ≤ C.cost * ((m : ℝ) - 1) := (div_le_iff₀ hmR').mp hcost
      exact h.trans_eq (mul_comm _ _)

theorem ForestExtension.extendCover_cost [Fintype I] (X : ForestExtension G H G' H')
    (hm : 2 ≤ m) (C : FractionalCover G H I) (hcost : (m : ℝ) / ((m : ℝ) - 1) ≤ C.cost) :
    (X.extendCover hm C hcost).cost = C.cost := by
  simp only [FractionalCover.cost, extendCover, Fintype.sum_prod_type,
    sum_div_card (show 0 < m by omega)]

theorem ForestExtension.fractionalExact (X : ForestExtension G H G' H') (hm : 2 ≤ m)
    {β : ℝ} (hβ : (m : ℝ) / ((m : ℝ) - 1) ≤ β) (hf : FractionalExact G H β) :
    FractionalExact G' H' β := by
  constructor
  · obtain ⟨I, _, C, hC⟩ := hf.1
    have hcost : (m : ℝ) / ((m : ℝ) - 1) ≤ C.cost := hC.symm ▸ hβ
    exact ⟨_, inferInstance, X.extendCover hm C hcost, (X.extendCover_cost hm C hcost).trans hC⟩
  · rintro c ⟨I, _, C, hC⟩
    exact hf.2 c ⟨I, inferInstance, X.restrictCover C, (X.restrictCover_cost C).trans hC⟩

theorem ForestExtension.coveringNumbers (X : ForestExtension G H G' H') (hm : 2 ≤ m)
    {c : ℕ} {β : ℝ} (hβ₁ : 1 < β) (hβ : (m : ℝ) / ((m : ℝ) - 1) ≤ β)
    (hc : G.ExactColouring H c) (hf : FractionalExact G H β) :
    G'.ExactColouring H' c ∧ FractionalExact G' H' β :=
  ⟨X.exactColouring hm (two_le_of_fractionalExact hβ₁ hc.1 hf) hc, X.fractionalExact hm hβ hf⟩

#print axioms fractionalFeasible_of_colouring
#print axioms two_le_of_fractionalExact
#print axioms ForestExtension.restrictCover
#print axioms ForestExtension.restrictCover_cost
#print axioms ForestExtension.extendCover
#print axioms ForestExtension.extendCover_cost
#print axioms ForestExtension.fractionalExact
#print axioms ForestExtension.coveringNumbers

end
end Journal.ExtendEars
