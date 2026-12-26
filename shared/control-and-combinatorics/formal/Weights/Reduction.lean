import Weights.Represented
import Weights.FiniteQuotient

namespace Journal.Weights

open Set
open scoped BigOperators

variable {K E G : Type*} [Field K] [AddCommGroup G] {r : ℕ}

/-- Elements which are represented by nonzero columns. -/
abbrev Nonloop (v : E → Fin r → K) := {e : E // v e ≠ 0}

theorem singleBasisSums_nonloops (v : E → Fin r → K) (w : E → G) :
    singleBasisSums (fun e : Nonloop v => v e.val) (fun e => w e.val) = singleBasisSums v w := by
  ext s
  constructor
  · rintro ⟨b, hb, hs⟩
    exact ⟨fun i => (b i).val, hb, hs⟩
  · rintro ⟨b, hb, hs⟩
    exact ⟨fun i => ⟨b i, hb.ne_zero_column i⟩, hb, hs⟩

omit [AddCommGroup G] in
theorem fibreRankSum_nonloops (v : E → Fin r → K) (W : E → Set G) :
    fibreRankSum (fun e : Nonloop v => v e.val) (fun e => W e.val) = fibreRankSum v W := by
  apply finsum_congr
  intro g
  apply congrArg (fun P : Submodule K (Fin r → K) => Module.finrank K P)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    exact Submodule.subset_span ⟨e.val, he, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    by_cases hz : v e = 0
    · rw [hz]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨e, hz⟩, he, rfl⟩

/-- The labels that occur on nonloops, including all admissible choices. -/
def effectiveLabels (v : E → Fin r → K) (W : E → Set G) : Set G :=
  {g | ∃ e, v e ≠ 0 ∧ g ∈ W e}

omit [AddCommGroup G] in
theorem range_nonloop_copy_label (v : E → Fin r → K) (W : E → Set G) :
    range (fun e : Nonloop (fun c : Copy W => v c.1) => e.val.2.val) = effectiveLabels v W := by
  ext g
  constructor
  · rintro ⟨⟨⟨e, w, hw⟩, hz⟩, rfl⟩
    exact ⟨e, hz, hw⟩
  · rintro ⟨e, hz, hw⟩
    exact ⟨⟨⟨e, g, hw⟩, hz⟩, rfl⟩

def differenceSet (P : Set G) : Set G := {g | ∃ a ∈ P, ∃ b ∈ P, a - b = g}

abbrev differenceGroup (P : Set G) := AddSubgroup.closure (differenceSet P)

theorem finite_differenceSet {P : Set G} (hP : P.Finite) : (differenceSet P).Finite := by
  let : Finite P := hP
  have he : differenceSet P = range (fun t : P × P => t.1.val - t.2.val) := by
    ext g
    constructor
    · rintro ⟨a, ha, b, hb, he⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), he⟩
    · rintro ⟨⟨a, b⟩, he⟩
      exact ⟨a, a.property, b, b.property, he⟩
  rw [he]
  exact Set.finite_range _

theorem singleBasisSums_translate (v : E → Fin r → K) (w : E → G) (a : G) :
    singleBasisSums v (fun e => w e - a) = (fun s : G => s - r • a) '' singleBasisSums v w := by
  have hsum (b : Fin r → E) : (∑ i, (w (b i) - a)) = (∑ i, w (b i)) - r • a := by
    simp [Finset.sum_sub_distrib]
  ext z
  constructor
  · rintro ⟨b, hb, hz⟩
    exact ⟨∑ i, w (b i), ⟨b, hb, rfl⟩, (hsum b).symm.trans hz⟩
  · rintro ⟨s, ⟨b, hb, hs⟩, hz⟩
    change (∑ i, w (b i)) = s at hs
    exact ⟨b, hb, (hsum b).trans (by rw [hs]; exact hz)⟩

theorem fibreRankSum_translate (v : E → Fin r → K) (w : E → G) (a : G) :
    fibreRankSum v (singletonLists fun e => w e - a) = fibreRankSum v (singletonLists w) := by
  apply finsum_eq_of_bijective (Equiv.addRight a) (Equiv.addRight a).bijective
  intro g
  have heq : {e | g ∈ singletonLists (fun e => w e - a) e} =
      {e | g + a ∈ singletonLists w e} := by
    ext e
    change g = w e - a ↔ g + a = w e
    exact eq_sub_iff_add_eq
  exact congrArg (fun s : Set E => Module.finrank K (Submodule.span K (v '' s))) heq

theorem aperiodic_translate {T : Set G} (ha : Aperiodic T) (a : G) :
    Aperiodic ((fun x => x - a) '' T) := by
  have hm (x : G) : x - a ∈ (fun y => y - a) '' T ↔ x ∈ T := by
    constructor
    · rintro ⟨y, hy, he⟩
      exact sub_left_injective he ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  intro h hh
  apply ha h
  apply mem_periods.mpr
  intro x
  have he : (x - a) + h = (x + h) - a := by abel
  simpa only [he, hm] using mem_periods.mp hh (x - a)

theorem aperiodic_of_injective_image {Q : Type*} [AddCommGroup Q] (q : G →+ Q)
    (hq : Function.Injective q) {T : Set G} (ha : Aperiodic (q '' T)) : Aperiodic T := by
  intro h hh
  have hi : q h ∈ periods (q '' T) := by
    apply mem_periods_iff_image_eq.mpr
    calc
      (fun x => x + q h) '' (q '' T) = (fun x => q (x + h)) '' T := by
        rw [Set.image_image]
        simp only [map_add]
      _ = q '' ((fun x => x + h) '' T) := by rw [Set.image_image]
      _ = q '' T := congrArg (fun U : Set G => q '' U) (mem_periods_iff_image_eq.mp hh)
  exact hq ((ha (q h) hi).trans (map_zero q).symm)

/-- Center the labels at one occurring label. The new group uses the closure of
    differences of the original labels, even when the ambient group is infinite. -/
def centeredLabel (w : E → G) (a : E) (e : E) : differenceGroup (range w) :=
  ⟨w e - w a, AddSubgroup.subset_closure ⟨w e, ⟨e, rfl⟩, w a, ⟨a, rfl⟩, rfl⟩⟩

/-- The aperiodic singleton problem projects to a finite weight group with the
    same rank sum and number of sums, preserving the required tame restriction. -/
theorem finite_single_reduction [Finite E] (v : E → Fin r → K) (w : E → G) (a : E)
    (hb : ∃ b, IsColumnBasis v b) (ha : Aperiodic (singleBasisSums v w))
    {p : ℕ} (hp : 0 < p) (ht : NoNTorsion p (differenceGroup (range w))) :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Finite B) (w' : E → B),
      Aperiodic (singleBasisSums v w') ∧ NoNTorsion p B ∧
        (singleBasisSums v w').ncard = (singleBasisSums v w).ncard ∧
        fibreRankSum v (singletonLists w') = fibreRankSum v (singletonLists w) := by
  let D := differenceGroup (range w)
  let u := centeredLabel w a
  let S := singleBasisSums v w
  let T := singleBasisSums v u
  have hcoe : D.subtype '' T = (fun s : G => s - r • w a) '' S := by
    rw [← singleBasisSums_comp, ← singleBasisSums_translate]
    rfl
  have ha' : Aperiodic T := aperiodic_of_injective_image D.subtype Subtype.val_injective
    (hcoe.symm ▸ aperiodic_translate ha (r • w a))
  have hne : T.Nonempty := by
    obtain ⟨b, hb⟩ := hb
    exact ⟨_, b, hb, rfl⟩
  let : IsAddFG D := isAddFG_closure_finite (finite_differenceSet (Set.finite_range w))
  obtain ⟨B, hB, hfinite, q, hi, hc, haB, htB⟩ := exists_aperiodic_finite_projection
    (P := range u) (T := T) (Set.finite_range u) (singleBasisSums_finite v u) hne ha' hp ht
  refine ⟨B, hB, hfinite, q ∘ u, ?_, htB, ?_, ?_⟩
  · rwa [singleBasisSums_comp]
  · rw [singleBasisSums_comp, hc, ← Set.ncard_image_of_injective T Subtype.val_injective]
    change (D.subtype '' T).ncard = S.ncard
    rw [hcoe, Set.ncard_image_of_injective S sub_left_injective]
  · rw [fibreRankSum_single_comp v u q hi,
      ← fibreRankSum_single_comp v u D.subtype Subtype.val_injective.injOn]
    exact fibreRankSum_translate v w (w a)

end Journal.Weights

#print axioms Journal.Weights.singleBasisSums_nonloops
#print axioms Journal.Weights.fibreRankSum_nonloops
#print axioms Journal.Weights.range_nonloop_copy_label
#print axioms Journal.Weights.fibreRankSum_translate
#print axioms Journal.Weights.finite_single_reduction
