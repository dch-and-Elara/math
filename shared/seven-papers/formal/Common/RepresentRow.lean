import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.Rat

namespace Journal.Forests.Representation

open Module BigOperators

/-- Finitely many nonzero rational linear forms can all be made nonzero at
one point. In the induction step a line has only finitely many bad parameters. -/
theorem exists_avoid_forms {I X : Type*} [AddCommGroup X] [Module ℚ X]
    (s : Finset I) (φ : I → X →ₗ[ℚ] ℚ) (h : ∀ i ∈ s, φ i ≠ 0) :
    ∃ x, ∀ i ∈ s, φ i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hφi := h i (Finset.mem_insert_self i s)
    obtain ⟨y, hy⟩ : ∃ y, φ i y ≠ 0 := by
      by_contra! hzero
      exact hφi (LinearMap.ext hzero)
    let bad := (insert i s).image (fun j => -(φ j x) / φ j y)
    let : Infinite ℚ := Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨x + t • y, fun j hj hzero => ?_⟩
    have hsum : φ j x + t * φ j y = 0 := by
      simpa [smul_eq_mul] using hzero
    by_cases hyj : φ j y = 0
    · have hji : j ≠ i := fun he => hy (he ▸ hyj)
      exact hx j ((Finset.mem_insert.mp hj).resolve_left hji) (by simpa [hyj] using hsum)
    · apply ht
      apply Finset.mem_image.mpr
      refine ⟨j, hj, ?_⟩
      apply (div_eq_iff hyj).mpr
      calc
        -(φ j x) = t * φ j y := neg_eq_of_add_eq_zero_right hsum

section Product

variable {X Y : Type*} [AddCommGroup X] [Module ℚ X] [Module.Finite ℚ X]
  [AddCommGroup Y] [Module ℚ Y]

/-- The rank gain of a new row is the rank of its restriction to the old kernel. -/
theorem rank_prod (f : X →ₗ[ℚ] Y) (g : X →ₗ[ℚ] ℚ) :
    finrank ℚ (LinearMap.range (f.prod g)) =
      finrank ℚ (LinearMap.range f) + finrank ℚ (LinearMap.range (g.domRestrict f.ker)) := by
  have hle : (f.prod g).ker ≤ f.ker := by
    intro x hx
    exact congrArg Prod.fst (LinearMap.mem_ker.mp hx)
  have hk : (g.domRestrict f.ker).ker = ((f.prod g).ker).comap f.ker.subtype := by
    ext x
    simp [LinearMap.mem_ker]
  have he := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := (f.prod g).finrank_range_add_finrank_ker
  have h3 := (g.domRestrict f.ker).finrank_range_add_finrank_ker
  rw [hk, he] at h3
  omega

end Product

section Columns

variable {E V : Type*} [AddCommGroup V] [Module ℚ V]

noncomputable def columnRank (v : E → V) (s : Finset E) : Nat :=
  finrank ℚ (Submodule.span ℚ (Set.range fun e : s => v e))

theorem columnRank_span_image (v : E → V) (s : Finset E) :
    columnRank v s = finrank ℚ (Submodule.span ℚ (v '' (s : Set E))) := by
  have h : (Set.range fun e : s => v e) = v '' (s : Set E) := by ext; simp
  rw [columnRank, h]

noncomputable def combination (v : E → V) (s : Finset E) : (s → ℚ) →ₗ[ℚ] V :=
  Fintype.linearCombination ℚ (fun e : s => v e)

theorem columnRank_eq_range (v : E → V) (s : Finset E) :
    columnRank v s = finrank ℚ (LinearMap.range (combination v s)) := by
  rw [columnRank, combination, Fintype.range_linearCombination]

theorem columnRank_le (v : E → V) (s : Finset E) : columnRank v s ≤ s.card := by
  rw [columnRank_eq_range]
  simpa [Module.finrank_pi] using (combination v s).finrank_range_le

private noncomputable def rowForm (s : Finset E) (c : s → ℚ) : (E → ℚ) →ₗ[ℚ] ℚ :=
  ∑ e : s, c e • LinearMap.proj (e : E)

private theorem rowForm_apply (s : Finset E) (c : s → ℚ) (row : E → ℚ) :
    rowForm s c row = combination row s c := by
  simp [rowForm, combination, Fintype.linearCombination_apply]

private theorem rowForm_ne_zero (s : Finset E) {c : s → ℚ} (hc : c ≠ 0) :
    rowForm s c ≠ 0 := by
  classical
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  intro h
  apply he
  let probe : E → ℚ := Pi.single (e : E) 1
  have hv := LinearMap.congr_fun h probe
  rw [rowForm_apply] at hv
  have hs (a : s) : probe a.val = if a = e then 1 else 0 := by
    by_cases ha : a = e
    · subst a
      simp [probe]
    · have hva : a.val ≠ e.val := fun h => ha (Subtype.ext h)
      simp [probe, ha, hva]
  have hc' : combination probe s c = c e := by
    rw [combination, Fintype.linearCombination_apply]
    simp only [hs, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simpa [hc'] using hv

private theorem combination_prod (v : E → V) (row : E → ℚ) (s : Finset E) :
    combination (fun e => (v e, row e)) s = (combination v s).prod (combination row s) := by
  apply LinearMap.ext
  intro c
  apply Prod.ext <;> simp [combination, Fintype.linearCombination_apply,
    Prod.fst_sum, Prod.snd_sum]

private theorem exists_relation (v : E → V) (s : Finset E) (h : columnRank v s < s.card) :
    ∃ c : s → ℚ, combination v s c = 0 ∧ c ≠ 0 := by
  by_contra! hnone
  have hk : (combination v s).ker = ⊥ := LinearMap.ker_eq_bot'.mpr hnone
  have hr := (combination v s).finrank_range_add_finrank_ker
  rw [hk, finrank_bot, add_zero, ← columnRank_eq_range, Module.finrank_pi, Fintype.card_coe] at hr
  omega

/-- A single rational row raises every nonsaturated subset rank by one,
simultaneously, and preserves the full rank of every independent subset. -/
theorem exists_add_row [Fintype E] (v : E → V) :
    ∃ row : E → ℚ, ∀ s : Finset E, columnRank (fun e => (v e, row e)) s =
      min s.card (columnRank v s + 1) := by
  classical
  let dep : Finset (Finset E) := Finset.univ.filter (fun s => columnRank v s < s.card)
  have hd (s : Finset E) (h : s ∈ dep) : columnRank v s < s.card := (Finset.mem_filter.mp h).2
  let c (s : Finset E) : s → ℚ :=
    if h : s ∈ dep then (exists_relation v s (hd s h)).choose else 0
  have hc (s : Finset E) (h : s ∈ dep) :
      combination v s (c s) = 0 ∧ c s ≠ 0 := by
    simpa only [c, dite_eq_left h] using (exists_relation v s (hd s h)).choose_spec
  obtain ⟨row, hr⟩ := exists_avoid_forms dep (fun s => rowForm s (c s))
    (fun s h => rowForm_ne_zero s (hc s h).2)
  refine ⟨row, fun s => ?_⟩
  have hrank :=
    rank_prod (combination v s) (combination row s)
  rw [← combination_prod, ← columnRank_eq_range, ← columnRank_eq_range] at hrank
  let r := (combination row s).domRestrict (combination v s).ker
  have hgain : finrank ℚ (LinearMap.range r) ≤ 1 := by
    simpa using (LinearMap.range r).finrank_le
  change columnRank (fun e => (v e, row e)) s =
    columnRank v s + finrank ℚ (LinearMap.range r) at hrank
  have hnew := columnRank_le (fun e => (v e, row e)) s
  have hold := columnRank_le v s
  by_cases hs : s ∈ dep
  · have hne : LinearMap.range r ≠ ⊥ := by
      intro hbot
      have hr0 : r = 0 := LinearMap.range_eq_bot.mp hbot
      have hz := LinearMap.congr_fun hr0 ⟨c s, LinearMap.mem_ker.mpr (hc s hs).1⟩
      apply hr s hs
      rw [rowForm_apply]
      exact hz
    have hp := Submodule.one_le_finrank_iff.mpr hne
    have hlt := hd s hs
    omega
  · have hn : ¬ columnRank v s < s.card := by simpa [dep] using hs
    omega

end Columns

#print axioms exists_avoid_forms
#print axioms exists_add_row

end Journal.Forests.Representation
