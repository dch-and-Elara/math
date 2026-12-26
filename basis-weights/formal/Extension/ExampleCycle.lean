import Extension.Extrema
import Mathlib.Combinatorics.Matroid.IndepAxioms

open Set Matroid Journal.Weights

namespace SS3

/-- The uniform matroid of corank one on the edges of an `n)-cycle. -/
noncomputable def exampleCycleMatroid (n : ℕ) (hn : 0 < n) : Matroid (Fin n) :=
  Matroid.ofIsBaseOfFinite (Set.toFinite (univ : Set (Fin n)))
    (fun B => ∃ i : Fin n, B = ({i} : Set (Fin n))ᶜ)
    ⟨_, ⟨⟨0, hn⟩, rfl⟩⟩
    (by
      rintro X Y ⟨i, rfl⟩ ⟨j, rfl⟩ e he
      have hei : e ≠ i := he.1
      have hej : e = j := by simpa using he.2
      subst e
      have hij := Ne.symm hei
      refine ⟨i, ⟨hij, by simp⟩, j, ?_⟩
      ext x
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨_, hxj⟩)
        · exact hij
        · exact hxj
      · intro hxj
        by_cases hxi : x = i
        · exact Or.inl hxi
        · exact Or.inr ⟨hxi, hxj⟩)
    (fun _ _ => subset_univ _)

theorem exampleCycleMatroid_isBase_iff (n : ℕ) (hn : 0 < n) (B : Set (Fin n)) :
    (exampleCycleMatroid n hn).IsBase B ↔ ∃ i : Fin n, B = ({i} : Set (Fin n))ᶜ :=
  Iff.rfl

private theorem exampleCycle_erase_isBase (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (exampleCycleMatroid n hn).IsBase ((Finset.univ.erase i : Finset (Fin n)) : Set (Fin n)) :=
  ⟨i, by simp [Set.compl_eq_univ_sdiff]⟩

theorem exampleCycleMatroid_rank (n : ℕ) (hn : 0 < n) :
    rank (exampleCycleMatroid n hn) = n - 1 := by
  have h := congrArg ENat.toNat (exampleCycle_erase_isBase n hn ⟨0, hn⟩).encard_eq_eRank
  simpa only [rank, ← Set.ncard_def, Set.ncard_coe_finset,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] using h.symm

/-- The original integer label of an edge. -/
def exampleCycleLabel {n : ℕ} (i : Fin n) : ℤ :=
  i.val

/-- Edge zero may also take label one. -/
def exampleCycleWeights {n : ℕ} (i : Fin n) : Set ℤ :=
  if i.val = 0 then {exampleCycleLabel i, 1} else {exampleCycleLabel i}

private theorem mem_exampleCycleWeights {n : ℕ} {i : Fin n} {g : ℤ} :
    g ∈ exampleCycleWeights i ↔ g = exampleCycleLabel i ∨ i.val = 0 ∧ g = 1 := by
  by_cases hi : i.val = 0 <;> simp [exampleCycleWeights, hi]

theorem exampleCycleWeights_valid (n : ℕ) : Valid (@exampleCycleWeights n) :=
  fun i => ⟨exampleCycleLabel i, mem_exampleCycleWeights.mpr (Or.inl rfl)⟩

theorem exampleCycleWeights_finite {n : ℕ} (i : Fin n) : (exampleCycleWeights i).Finite := by
  by_cases hi : i.val = 0 <;> simp [exampleCycleWeights, hi]

private theorem exampleCycleLabel_injective (n : ℕ) :
    Function.Injective (@exampleCycleLabel n) := by
  intro i j h
  apply Fin.ext
  change (i.val : ℤ) = j.val at h
  exact_mod_cast h

/-- The sum of the original edge labels. -/
def exampleCycleTotal (n : ℕ) : ℤ :=
  ∑ i : Fin n, exampleCycleLabel i

private theorem exampleCycle_sum_erase {n : ℕ} (i : Fin n) :
    (∑ e ∈ Finset.univ.erase i, exampleCycleLabel e) =
      exampleCycleTotal n - exampleCycleLabel i := by
  apply eq_sub_of_add_eq
  exact Finset.sum_erase_add _ _ (Finset.mem_univ i)

/-- The extra label repeats a sum obtained by deleting the preceding edge. -/
theorem exampleCycle_sums_eq_range (n : ℕ) (hn : 0 < n) :
    sums (exampleCycleMatroid n hn) exampleCycleWeights =
      Set.range (fun i : Fin n => exampleCycleTotal n - exampleCycleLabel i) := by
  classical
  ext s
  constructor
  · rintro ⟨B, hB, f, hf, rfl⟩
    obtain ⟨i, hi⟩ := (exampleCycleMatroid_isBase_iff n hn B).mp hB
    have hErase : B = Finset.univ.erase i := by
      apply Finset.coe_injective
      simpa [Set.compl_eq_univ_sdiff] using hi
    by_cases h : ∃ j ∈ B, f j ≠ exampleCycleLabel j
    · obtain ⟨j, hj, hjne⟩ := h
      obtain ⟨hj0, hjf⟩ := (mem_exampleCycleWeights.mp (hf j hj)).resolve_left hjne
      have hji : j ≠ i := (Finset.mem_erase.mp (hErase ▸ hj)).1
      have hi0 : i.val ≠ 0 := fun hz => hji (Fin.ext (hj0.trans hz.symm))
      have heq : (∑ e ∈ B.erase j, f e) = ∑ e ∈ B.erase j, exampleCycleLabel e := by
        apply Finset.sum_congr rfl
        intro e he
        refine (mem_exampleCycleWeights.mp (hf e (Finset.mem_of_mem_erase he))).resolve_right ?_
        exact fun he0 => (Finset.mem_erase.mp he).1 (Fin.ext (he0.1.trans hj0.symm))
      have hz : exampleCycleLabel j = 0 := by simp [exampleCycleLabel, hj0]
      have hsum : (∑ e ∈ B, f e) = (∑ e ∈ B, exampleCycleLabel e) + 1 := by
        rw [← Finset.add_sum_erase B f hj, ← Finset.add_sum_erase B exampleCycleLabel hj, heq, hjf, hz]
        omega
      refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      rw [hsum, hErase, exampleCycle_sum_erase]
      change exampleCycleTotal n - ((i.val - 1 : ℕ) : ℤ) =
        exampleCycleTotal n - (i.val : ℤ) + 1
      omega
    · have heq : (∑ e ∈ B, f e) = ∑ e ∈ B, exampleCycleLabel e := by
        exact Finset.sum_congr rfl fun j hj => not_not.mp (fun hjne => h ⟨j, hj, hjne⟩)
      exact ⟨i, (exampleCycle_sum_erase i).symm.trans (by rw [heq, hErase])⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Finset.univ.erase i, exampleCycle_erase_isBase n hn i, exampleCycleLabel,
      fun j _ => mem_exampleCycleWeights.mpr (Or.inl rfl), exampleCycle_sum_erase i⟩

theorem exampleCycle_sums_ncard (n : ℕ) (hn : 0 < n) :
    (sums (exampleCycleMatroid n hn) exampleCycleWeights).ncard = n := by
  rw [exampleCycle_sums_eq_range, Set.ncard_range_of_injective]
  · simp
  · intro i j hij
    change exampleCycleTotal n - exampleCycleLabel i = exampleCycleTotal n - exampleCycleLabel j at hij
    exact exampleCycleLabel_injective n (by omega)

theorem exampleCycle_periods (n : ℕ) (hn : 0 < n) :
    periods (sums (exampleCycleMatroid n hn) exampleCycleWeights) = ⊥ := by
  rw [exampleCycle_sums_eq_range]
  let s := exampleCycleTotal n
  have htop : s ∈ Set.range (fun i : Fin n => s - exampleCycleLabel i) :=
    ⟨⟨0, hn⟩, by simp [exampleCycleLabel]⟩
  have hbound {x : ℤ} (hx : x ∈ Set.range (fun i : Fin n => s - exampleCycleLabel i)) : x ≤ s := by
    obtain ⟨i, rfl⟩ := hx
    change s - (i.val : ℤ) ≤ s
    omega
  apply le_antisymm ?_ bot_le
  intro t ht
  have h₁ := hbound ((mem_periods.mp ht s).mpr htop)
  have htop' : s - t + t ∈ Set.range (fun i : Fin n => s - exampleCycleLabel i) := by
    rwa [sub_add_cancel]
  have h₂ := hbound ((mem_periods.mp ht (s - t)).mp htop')
  exact AddSubgroup.mem_bot.mpr (by omega)

private theorem exampleCycle_fibre_ncard {n : ℕ} (hn : 4 ≤ n) {g : ℤ}
    (hg : g ∈ Set.range (@exampleCycleLabel n)) :
    (fibre (@exampleCycleWeights n) g).ncard = 1 + if g = 1 then 1 else 0 := by
  by_cases h : g = 1
  · subst g
    let z : Fin n := ⟨0, by omega⟩
    let o : Fin n := ⟨1, by omega⟩
    have hne : o ≠ z := by
      intro h
      have hval : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
    have hc : fibre (@exampleCycleWeights n) 1 = ({o, z} : Set (Fin n)) := by
      ext i
      change 1 ∈ exampleCycleWeights i ↔ i = o ∨ i = z
      have h₁ : 1 = exampleCycleLabel i ↔ i = o := by
        change exampleCycleLabel o = exampleCycleLabel i ↔ i = o
        rw [(exampleCycleLabel_injective n).eq_iff, eq_comm]
      have h₀ : i.val = 0 ↔ i = z := by
        change i.val = z.val ↔ i = z
        exact Fin.val_injective.eq_iff
      simp [mem_exampleCycleWeights, h₀, h₁]
    simp [hc, Set.ncard_pair hne]
  · obtain ⟨i, hi⟩ := hg
    have hc : fibre (@exampleCycleWeights n) g = {i} := by
      ext e
      change g ∈ exampleCycleWeights e ↔ e = i
      rw [mem_exampleCycleWeights, or_iff_left (fun hh => h hh.2), ← hi,
        (exampleCycleLabel_injective n).eq_iff, eq_comm]
    simp [hc, h]

private theorem exampleCycle_indep_of_ne_univ {n : ℕ} (hn : 0 < n) {X : Set (Fin n)}
    (hX : X ≠ univ) : (exampleCycleMatroid n hn).Indep X := by
  obtain ⟨i, hi⟩ := Set.nonempty_compl.mpr hX
  have hB : (exampleCycleMatroid n hn).IsBase ({i} : Set (Fin n))ᶜ := ⟨i, rfl⟩
  exact hB.indep.subset (fun _ he hei => hi ((Set.mem_singleton_iff.mp hei) ▸ he))

/-- The independent sets are exactly those in the rank-`(n - 1)`
truncation of the free matroid. -/
theorem exampleCycleMatroid_indep_iff (n : ℕ) (hn : 0 < n) (X : Set (Fin n)) :
    (exampleCycleMatroid n hn).Indep X ↔ X.ncard ≤ n - 1 := by
  constructor
  · intro h
    rw [← exampleCycleMatroid_rank n hn]
    exact ENat.toNat_le_toNat h.encard_le_eRank ((Matroid.eRank_ne_top_iff _).2 inferInstance)
  · intro h
    apply exampleCycle_indep_of_ne_univ hn
    intro he
    rw [he, Set.ncard_univ, Nat.card_fin] at h
    omega

private theorem exampleCycle_rk_eq_ncard {n : ℕ} (hn : 0 < n) {X : Set (Fin n)}
    (hX : X ≠ univ) : rk (exampleCycleMatroid n hn) X = X.ncard :=
  congrArg ENat.toNat (exampleCycle_indep_of_ne_univ hn hX).eRk_eq_encard

theorem exampleCycle_mass (n : ℕ) (hn : 4 ≤ n) :
    mass (exampleCycleMatroid n (by omega)) exampleCycleWeights = n + 1 := by
  classical
  let M := exampleCycleMatroid n (by omega)
  let T := (Finset.univ : Finset (Fin n)).image exampleCycleLabel
  have h₁ : (1 : ℤ) ∈ T :=
    Finset.mem_image.mpr ⟨(⟨1, by omega⟩ : Fin n), Finset.mem_univ _, rfl⟩
  have hs : Function.support (fun g => rk M (fibre exampleCycleWeights g)) ⊆ (T : Set ℤ) := by
    intro g hg
    by_contra h
    have hf : fibre (@exampleCycleWeights n) g = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro e he
      rcases mem_exampleCycleWeights.mp he with he | he
      · exact h (he ▸ Finset.mem_image_of_mem exampleCycleLabel (Finset.mem_univ e))
      · exact h (he.2.symm ▸ h₁)
    exact hg (by simp [hf, rk])
  change (∑ᶠ g, rk M (fibre exampleCycleWeights g)) = n + 1
  rw [finsum_eq_sum_of_support_subset _ hs]
  calc
    _ = ∑ g ∈ T, (1 + if g = 1 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro g hg
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hg
      have hc := exampleCycle_fibre_ncard hn (show g ∈ Set.range (@exampleCycleLabel n) from ⟨i, hi⟩)
      have hproper : fibre (@exampleCycleWeights n) g ≠ univ := by
        intro h
        rw [h, Set.ncard_univ, Nat.card_fin] at hc
        split at hc <;> omega
      rw [exampleCycle_rk_eq_ncard _ hproper, hc]
    _ = n + 1 := by
      have hcard : T.card = n := by
        simp [T, Finset.card_image_of_injective _ (exampleCycleLabel_injective n)]
      simp [Finset.sum_add_distrib, hcard, h₁]

theorem exampleCycle_mandatory (n : ℕ) (hn : 0 < n) (g : ℤ) :
    mandatory (exampleCycleMatroid n hn) exampleCycleWeights g = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ∀ j, exampleCycleLabel j = g → j = i := by
    by_cases hg : g ∈ Set.range (@exampleCycleLabel n)
    · obtain ⟨i, hi⟩ := hg
      exact ⟨i, fun j hj => exampleCycleLabel_injective n (hj.trans hi.symm)⟩
    · exact ⟨⟨0, hn⟩, fun j hj => (hg ⟨j, hj⟩).elim⟩
  have hz : 0 ∈ basisLabelCounts (exampleCycleMatroid n hn) exampleCycleWeights g := by
    refine ⟨({i} : Set (Fin n))ᶜ, ⟨i, rfl⟩, exampleCycleLabel,
      fun e _ => mem_exampleCycleWeights.mpr (Or.inl rfl), ?_⟩
    have he : {e ∈ ({i} : Set (Fin n))ᶜ | exampleCycleLabel e = g} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro j ⟨hj, hlabel⟩
      exact hj (Set.mem_singleton_iff.mpr (hi j hlabel))
    rw [he, Set.ncard_empty]
  exact Nat.eq_zero_of_le_zero
    ((isLeast_basisLabelCounts _ _ (exampleCycleWeights_valid n) g).2 hz)

/-- The circle example has excesses `2` and `n - 1`, and its sumset has
`n` elements with trivial period subgroup. -/
theorem exampleCycle_statistics (n : ℕ) (hn : 4 ≤ n) :
    let M := exampleCycleMatroid n (by omega)
    let W := @exampleCycleWeights n
    upperExcess M W = 2 ∧ lowerExcess M W = n - 1 ∧
      (sums M W).ncard = n ∧ periods (sums M W) = ⊥ := by
  dsimp only
  refine ⟨?_, ?_, exampleCycle_sums_ncard n _, exampleCycle_periods n _⟩
  · rw [upperExcess, exampleCycle_mass n hn, exampleCycleMatroid_rank]
    omega
  · simp [lowerExcess, exampleCycle_mandatory, exampleCycleMatroid_rank]

/-- The primal lower bound is three, while the two-sided lower bound is
strictly larger and equals the actual size of the sumset. -/
theorem exampleCycle_strict_improvement (n : ℕ) (hn : 4 ≤ n) :
    let M := exampleCycleMatroid n (by omega)
    let W := @exampleCycleWeights n
    1 + upperExcess M W = 3 ∧ 3 < 1 + spread M W ∧
      1 + spread M W = (sums M W).ncard := by
  dsimp only
  obtain ⟨hU, hV, _, _⟩ := exampleCycle_statistics n hn
  have hle : 2 ≤ n - 1 := by omega
  have hSpread : spread (exampleCycleMatroid n (by omega)) (@exampleCycleWeights n) =
      n - 1 := by
    rw [spread, hU, hV, max_eq_right hle]
  rw [hU, hSpread, exampleCycle_sums_ncard]
  omega

end SS3
