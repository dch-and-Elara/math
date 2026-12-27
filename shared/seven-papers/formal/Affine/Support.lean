import Affine.Alignment
import Mathlib.Combinatorics.Hall.Finite

open scoped BigOperators
open Finset Matrix Relation

namespace Affine

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Reaches (A : Matrix ι ι Bit) : ι → ι → Prop :=
  ReflTransGen (fun i j => A i j = 1)

theorem reaches_closed (A : Matrix ι ι Bit) (S : Finset ι)
    (h : ∀ i ∈ S, ∀ j, A i j = 1 → j ∈ S) {i j : ι}
    (p : Reaches A i j) (hi : i ∈ S) : j ∈ S := by
  induction p with
  | refl => exact hi
  | tail _ e ih => exact h _ ih _ e

theorem internal_allowed (A : Matrix ι ι Bit) (hd : ∀ i, A i i = 1)
    {i j : ι} (e : A i j = 1) (p : Reaches A j i) : Allowed A i j := by
  classical
  let N (k : ι) : Finset ι := univ.filter (fun l => A k l = 1 ∧ l ≠ j)
  have inner (S : Finset ι) (hi : i ∉ S) : S.card ≤ (S.biUnion N).card := by
    have hs : S.erase j ⊆ S.biUnion N := by
      intro l hl
      obtain ⟨hn, hl⟩ := mem_erase.mp hl
      exact mem_biUnion.mpr ⟨l, hl, by simp [N, hd l, hn]⟩
    by_cases hj : j ∈ S
    · have hleave : ∃ k ∈ S, ∃ l ∉ S, A k l = 1 := by
        by_contra! h
        exact hi (reaches_closed A S (fun k hk l hkl => by by_contra hl; exact h k hk l hl hkl) p hj)
      obtain ⟨k, hk, l, hl, hkl⟩ := hleave
      have hsub : insert l (S.erase j) ⊆ S.biUnion N := by
        apply insert_subset_iff.mpr
        exact ⟨mem_biUnion.mpr ⟨k, hk, by simp [N, hkl, Ne.symm (ne_of_mem_of_not_mem hj hl)]⟩, hs⟩
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (notMem_mono (erase_subset _ _) hl), card_erase_of_mem hj] at hc
      omega
    · rw [erase_eq_of_notMem hj] at hs
      exact card_le_card hs
  let T (k : ι) : Finset ι := if k = i then {j} else N k
  have hall (S : Finset ι) : S.card ≤ (S.biUnion T).card := by
    have hsub : (S.erase i).biUnion N ⊆ S.biUnion T := by
      intro l hl
      obtain ⟨k, hk, hl⟩ := mem_biUnion.mp hl
      exact mem_biUnion.mpr ⟨k, (mem_erase.mp hk).2, by simpa [T, (mem_erase.mp hk).1]⟩
    have hc := inner (S.erase i) (notMem_erase _ _)
    by_cases hi : i ∈ S
    · have hn : j ∉ (S.erase i).biUnion N := by simp [N]
      have hsub' : insert j ((S.erase i).biUnion N) ⊆ S.biUnion T :=
        insert_subset_iff.mpr ⟨mem_biUnion.mpr ⟨i, hi, by simp [T]⟩, hsub⟩
      have hcard := card_le_card hsub'
      rw [card_insert_of_notMem hn] at hcard
      rw [card_erase_of_mem hi] at hc
      omega
    · rw [erase_eq_of_notMem hi] at hc hsub
      exact hc.trans (card_le_card hsub)
  obtain ⟨f, hfinj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have hfi : f i = j := by simpa [T] using hf i
  refine ⟨Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩, ?_, hfi⟩
  intro k
  change A k (f k) = 1
  by_cases hki : k = i
  · subst k
    simpa [hfi] using e
  · exact (mem_filter.mp (show f k ∈ N k by simpa [T, hki] using hf k)).2.1

def ClosedRows (A : Matrix ι ι Bit) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, A i j = 0

theorem closedRows_reaches (A : Matrix ι ι Bit) {S : Finset ι} (hS : ClosedRows A S)
    {i j : ι} (p : Reaches A i j) (hi : i ∈ S) : j ∈ S :=
  reaches_closed A S (by
    intro k hk l hkl
    by_contra hl
    rw [hS k hk l hl] at hkl
    contradiction) p hi

noncomputable def component (A : Matrix ι ι Bit) (i : ι) : Finset ι := by
  classical
  exact univ.filter (fun j => Reaches A i j ∧ Reaches A j i)

theorem mem_component (A : Matrix ι ι Bit) (i j : ι) :
    j ∈ component A i ↔ Reaches A i j ∧ Reaches A j i := by
  classical
  simp [component]

theorem component_subset (A : Matrix ι ι Bit) {S : Finset ι} (hS : ClosedRows A S)
    {i : ι} (hi : i ∈ S) : component A i ⊆ S := by
  intro j hj
  exact closedRows_reaches A hS ((mem_component A i j).mp hj).1 hi

theorem source_component (A : Matrix ι ι Bit) {S : Finset ι} (hS : ClosedRows A S)
    (hSn : S.Nonempty) :
    ∃ i ∈ S, ClosedRows A (S \ component A i) := by
  classical
  let pred (i : ι) := S.filter (fun j => Reaches A j i)
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun i => (pred i).card) hSn
  refine ⟨i, hi, ?_⟩
  intro j hj k hk
  obtain ⟨hjS, hjB⟩ := mem_sdiff.mp hj
  by_cases hkS : k ∈ S
  · have hkB : k ∈ component A i := by simpa [mem_sdiff, hkS] using hk
    have hki := ((mem_component A i k).mp hkB).2
    by_contra! h
    have hjk : Reaches A j k := ReflTransGen.single (r := fun i j => A i j = 1) ((bit_cases _).resolve_left h)
    have hji := hjk.trans hki
    have hij : ¬ Reaches A i j := fun p => hjB ((mem_component A i j).mpr ⟨p, hji⟩)
    have hsub : pred j ⊂ pred i := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro l hl
        obtain ⟨hlS, hlj⟩ := mem_filter.mp hl
        exact mem_filter.mpr ⟨hlS, hlj.trans hji⟩
      · intro he
        have hm : i ∈ pred i := mem_filter.mpr ⟨hi, ReflTransGen.refl⟩
        rw [← he] at hm
        exact hij (mem_filter.mp hm).2
    exact (not_lt_of_ge (hmin j hjS)) (card_lt_card hsub)
  · exact hS j hjS k hkS

end Affine

