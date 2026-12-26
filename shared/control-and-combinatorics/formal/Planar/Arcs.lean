import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Journal.Planar

open Finset
open scoped Classical

/-- Intersection relation of equal-length open circular arcs, on representatives in `[0,L)`. -/
def arcConflict (L d x y : ℝ) : Prop := |x - y| < d ∨ L - |x - y| < d

theorem arcConflict_symm {L d x y : ℝ} : arcConflict L d x y ↔ arcConflict L d y x := by
  unfold arcConflict
  rw [abs_sub_comm]

/-- The periodic lift of the open circular arc beginning at `a`. -/
def periodicArc (L d a : ℝ) : Set ℝ :=
  {x | ∃ z : ℤ, a < x + (z : ℝ) * L ∧ x + (z : ℝ) * L < a + d}

theorem arcConflict_iff_intersects {L d a b : ℝ} (hd : 0 < d) (hdL : d ≤ L)
    (ha₀ : 0 ≤ a) (haL : a < L) (hb₀ : 0 ≤ b) (hbL : b < L) :
    arcConflict L d a b ↔ ((periodicArc L d a) ∩ (periodicArc L d b)).Nonempty := by
  have hL : 0 < L := hd.trans_le hdL
  have hinter : ∀ z : ℤ, |a - (b + (z : ℝ) * L)| < d →
      ((periodicArc L d a) ∩ (periodicArc L d b)).Nonempty := by
    intro z hz
    let w := b + (z : ℝ) * L
    change |a - w| < d at hz
    have hh := abs_lt.mp hz
    have hm : max a w < min (a + d) (w + d) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith [hh.2]⟩, ⟨by linarith [hh.1], by linarith⟩⟩
    obtain ⟨x, hl, hu⟩ := exists_between hm
    have hlo := max_lt_iff.mp hl
    have hhi := lt_min_iff.mp hu
    refine ⟨x, ⟨0, ?_⟩, ⟨-z, ?_⟩⟩
    · simpa using And.intro hlo.1 hhi.1
    · push_cast
      dsimp [w] at hlo hhi
      constructor <;> linarith [hlo.2, hhi.2]
  constructor
  · rintro (h | h)
    · exact hinter 0 (by simpa using h)
    · by_cases hab : b ≤ a
      · apply hinter 1
        rw [Int.cast_one, one_mul, abs_of_nonpos (by linarith)]
        rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
        linarith
      · apply hinter (-1)
        rw [Int.cast_neg, Int.cast_one, neg_one_mul, abs_of_nonneg (by linarith)]
        rw [abs_of_nonpos (by linarith)] at h
        linarith
  · rintro ⟨x, ⟨u, hua, hub⟩, ⟨v, hva, hvb⟩⟩
    let z : ℤ := u - v
    have hz : |a - (b + (z : ℝ) * L)| < d := by
      rw [abs_lt]
      dsimp [z]
      push_cast
      constructor <;> nlinarith only [hua, hub, hva, hvb]
    have habs := abs_lt.mp hz
    have hlo : -1 ≤ z := by
      by_contra h
      have hz' : (z : ℝ) ≤ -2 := by exact_mod_cast (show z ≤ -2 by omega)
      have hmul := mul_le_mul_of_nonneg_right hz' hL.le
      linarith [habs.2]
    have hhi : z ≤ 1 := by
      by_contra h
      have hz' : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 2 ≤ z by omega)
      have hmul := mul_le_mul_of_nonneg_right hz' hL.le
      linarith [habs.1]
    have hcases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases hcases with h | h | h
    · right
      rw [h, Int.cast_neg, Int.cast_one, neg_one_mul, abs_of_nonneg (by linarith)] at hz
      have ha : -(a - b) ≤ |a - b| := neg_le_abs _
      linarith
    · left
      simpa [h] using hz
    · right
      rw [h, Int.cast_one, one_mul, abs_of_nonpos (by linarith)] at hz
      linarith [le_abs_self (a - b)]

/-- A cut at `z`, expressed using the representative in `[0,L)`. -/
noncomputable def cutCoord (L z x : ℝ) : ℝ :=
  if z ≤ x then x - z else x - z + L

private theorem cutCoord_range {L z x : ℝ} (hz₀ : 0 ≤ z) (hzL : z < L)
    (hx₀ : 0 ≤ x) (hxL : x < L) :
    0 ≤ cutCoord L z x ∧ cutCoord L z x < L := by
  unfold cutCoord
  split <;> constructor <;> linarith

private theorem cutCoord_conflict {L d z x y : ℝ}
    (hx₀ : 0 ≤ x) (hxL : x < L) (hy₀ : 0 ≤ y) (hyL : y < L) :
    arcConflict L d (cutCoord L z x) (cutCoord L z y) ↔ arcConflict L d x y := by
  unfold cutCoord
  by_cases hx : z ≤ x <;> by_cases hy : z ≤ y <;> simp only [hx, hy, ite_true, ite_false]
  · simp only [arcConflict, show x - z - (y - z) = x - y by ring]
  · have hxy : 0 ≤ x - y := by linarith
    have hp : x - z - (y - z + L) ≤ 0 := by linarith
    unfold arcConflict
    rw [abs_of_nonneg hxy, abs_of_nonpos hp,
      show -(x - z - (y - z + L)) = L - (x - y) by ring, sub_sub_cancel]
    exact or_comm
  · have hxy : x - y ≤ 0 := by linarith
    have hp : 0 ≤ x - z + L - (y - z) := by linarith
    unfold arcConflict
    rw [abs_of_nonpos hxy, abs_of_nonneg hp,
      show x - z + L - (y - z) = L - (-(x - y)) by ring, sub_sub_cancel]
    exact or_comm
  · simp only [arcConflict, show x - z + L - (y - z + L) = x - y by ring]

section Finite

variable {I : Type*} [DecidableEq I]

/-- Greedy interval partition by earliest starting interval. The representatives
of the classes are themselves pairwise disjoint intervals. -/
theorem line_clique_partition (x : I → ℝ) {d : ℝ} (hd : 0 < d) (s : Finset I) :
    ∃ (reps : Finset I) (label : I → I), reps ⊆ s ∧
      (∀ i ∈ s, label i ∈ reps) ∧
      (∀ i ∈ s, ∀ j ∈ s, label i = label j → |x i - x j| < d) ∧
      (↑reps : Set I).Pairwise (fun i j => d ≤ |x i - x j|) := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  ·
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s x hs
      let far := s.filter (fun i => x a + d ≤ x i)
      have hfar : far ⊂ s := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.filter_subset _ _, fun he => ?_⟩
        have haf : a ∈ far := he.symm ▸ ha
        have := (Finset.mem_filter.mp haf).2
        linarith
      obtain ⟨reps, label, hrs, hlabel, hclique, hdisj⟩ := ih far hfar
      let l (i : I) := if x a + d ≤ x i then label i else a
      have hna : a ∉ reps := fun h => by
        have := (Finset.mem_filter.mp (hrs h)).2
        linarith
      refine ⟨insert a reps, l, ?_, ?_, ?_, ?_⟩
      · exact Finset.insert_subset ha (hrs.trans hfar.subset)
      · intro i hi
        by_cases hh : x a + d ≤ x i
        · exact Finset.mem_insert_of_mem (by simpa [l, hh] using hlabel i (Finset.mem_filter.mpr ⟨hi, hh⟩))
        · simp [l, hh]
      · intro i hi j hj hij
        by_cases hif : x a + d ≤ x i <;> by_cases hjf : x a + d ≤ x j
        · exact hclique i (Finset.mem_filter.mpr ⟨hi, hif⟩) j
            (Finset.mem_filter.mpr ⟨hj, hjf⟩) (by simpa [l, hif, hjf] using hij)
        · have hl := hlabel i (Finset.mem_filter.mpr ⟨hi, hif⟩)
          have he : label i = a := by simpa [l, hif, hjf] using hij
          exact (hna (he ▸ hl)).elim
        · have hl := hlabel j (Finset.mem_filter.mpr ⟨hj, hjf⟩)
          have he : a = label j := by simpa [l, hif, hjf] using hij
          exact (hna (he.symm ▸ hl)).elim
        · have hmi := hmin i hi
          have hmj := hmin j hj
          rw [abs_lt]
          constructor <;> linarith
      · intro i hi j hj hne
        rcases Finset.mem_insert.mp hi with rfl | hir
        · have hj' := hrs ((Finset.mem_insert.mp hj).resolve_left hne.symm)
          have hf := (Finset.mem_filter.mp hj').2
          rw [abs_of_nonpos (by linarith)]
          linarith
        · rcases Finset.mem_insert.mp hj with rfl | hjr
          · have hf := (Finset.mem_filter.mp (hrs hir)).2
            exact le_trans (by linarith : d ≤ x i - x j) (le_abs_self _)
          · exact hdisj hir hjr hne
    · have he := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨∅, id, by simp, by simp, by simp, by simp⟩

variable [Fintype I]

omit [DecidableEq I] [Fintype I] in
private theorem cutCoord_nonconflict {L d : ℝ} {a : I → ℝ}
    (ha₀ : ∀ i, 0 ≤ a i) (haL : ∀ i, a i < L) (i j : I)
    (h : ¬arcConflict L d (a i) (a j)) :
    d ≤ cutCoord L (a i) (a j) ∧ cutCoord L (a i) (a j) ≤ L - d := by
  have hc : ¬arcConflict L d 0 (cutCoord L (a i) (a j)) := by
    have hh := (cutCoord_conflict (d := d) (z := a i) (ha₀ i) (haL i) (ha₀ j) (haL j)).not.mpr h
    have hzero : cutCoord L (a i) (a i) = 0 := by simp [cutCoord]
    rwa [hzero] at hh
  have hp := (cutCoord_range (ha₀ i) (haL i) (ha₀ j) (haL j)).1
  unfold arcConflict at hc
  rw [zero_sub, abs_neg, abs_of_nonneg hp, not_or, not_lt, not_lt] at hc
  exact ⟨hc.1, by linarith [hc.2]⟩

/-- The complement of one open arc splits into interval cliques. Appending
the cut arc to the greedy representatives produces a disjoint packing. -/
theorem arc_neighborhood_cliques {L d : ℝ} (hd : 0 < d) (a : I → ℝ)
    (ha₀ : ∀ i, 0 ≤ a i) (haL : ∀ i, a i < L) (i : I) :
    let s := Finset.univ.filter (fun j => ¬arcConflict L d (a i) (a j))
    ∃ (reps : Finset I) (label : I → I), reps ⊆ s ∧ i ∉ reps ∧
      (∀ j ∈ s, label j ∈ reps) ∧
      (∀ j ∈ s, ∀ k ∈ s, label j = label k → arcConflict L d (a j) (a k)) ∧
      (↑(insert i reps) : Set I).Pairwise (fun j k => ¬arcConflict L d (a j) (a k)) := by
  classical
  dsimp only
  let s := Finset.univ.filter (fun j => ¬arcConflict L d (a i) (a j))
  let x := cutCoord L (a i) ∘ a
  obtain ⟨reps, label, hrs, hl, hc, hp⟩ := line_clique_partition x hd s
  have his : i ∉ s := by
    simp [s, arcConflict, hd]
  refine ⟨reps, label, hrs, fun hi => his (hrs hi), hl, ?_, ?_⟩
  · intro j hj k hk he
    exact (cutCoord_conflict (z := a i) (ha₀ j) (haL j) (ha₀ k) (haL k)).mp
      (Or.inl (hc j hj k hk he))
  · have hdisj (j : I) (hj : j ∈ reps) : ¬arcConflict L d (a i) (a j) :=
      (Finset.mem_filter.mp (hrs hj)).2
    intro j hj k hk hne
    rcases Finset.mem_insert.mp hj with rfl | hjr
    · exact hdisj k ((Finset.mem_insert.mp hk).resolve_left hne.symm)
    · rcases Finset.mem_insert.mp hk with rfl | hkr
      · exact arcConflict_symm.not.mpr (hdisj _ hjr)
      · have hj' := cutCoord_nonconflict ha₀ haL i j (hdisj j hjr)
        have hk' := cutCoord_nonconflict ha₀ haL i k (hdisj k hkr)
        apply (cutCoord_conflict (z := a i) (ha₀ j) (haL j) (ha₀ k) (haL k)).not.mp
        unfold arcConflict
        rw [not_or, not_lt, not_lt]
        refine ⟨hp hjr hkr hne, ?_⟩
        have h : |x j - x k| ≤ L - d := by rw [abs_le]; constructor <;> dsimp [x] <;> linarith
        dsimp [x] at h
        linarith

omit [Fintype I] in
/-- On the circle, a packing of equal-length open arcs has at most
`floor (L / d)` elements, including the case of touching endpoints. -/
theorem arc_packing_card {L d : ℝ} (hd : 0 < d) (hdL : d ≤ L)
    (a : I → ℝ) (ha₀ : ∀ i, 0 ≤ a i) (haL : ∀ i, a i < L) (s : Finset I)
    (hpack : (↑s : Set I).Pairwise (fun i j => ¬arcConflict L d (a i) (a j))) :
    s.card ≤ ⌊L / d⌋₊ := by
  classical
  obtain hs | ⟨i, hi⟩ := s.eq_empty_or_nonempty
  · simp [hs]
  let x (j : I) := cutCoord L (a i) (a j)
  have hx₀ (j : I) : 0 ≤ x j := (cutCoord_range (ha₀ i) (haL i) (ha₀ j) (haL j)).1
  have hxL (j : I) (hj : j ∈ s) : x j ≤ L - d := by
    by_cases h : j = i
    · subst j
      simpa [x, cutCoord] using sub_nonneg.mpr hdL
    · exact (cutCoord_nonconflict ha₀ haL i j (hpack hi hj (Ne.symm h))).2
  let f (j : I) := ⌊x j / d⌋₊
  have hf (j : I) (hj : j ∈ s) : f j < ⌊L / d⌋₊ := by
    have hle := Nat.floor_le (div_nonneg (hx₀ j) hd.le)
    have hdiv : x j / d + 1 ≤ L / d := by
      calc
        x j / d + 1 = (x j + d) / d := by rw [add_div, div_self hd.ne']
        _ ≤ L / d := (div_le_div_iff_of_pos_right hd).mpr (by linarith [hxL j hj])
    have hsum : (f j : ℝ) + 1 ≤ L / d :=
      (add_le_add hle (le_refl (1 : ℝ))).trans hdiv
    exact Nat.succ_le_iff.mp (Nat.le_floor (by simpa only [Nat.cast_succ] using hsum))
  have hinj : Set.InjOn f s := by
    intro j hj k hk he
    by_contra hne
    have hnj : (f j : ℝ) ≤ x j / d := Nat.floor_le (div_nonneg (hx₀ j) hd.le)
    have hnk : (f k : ℝ) ≤ x k / d := Nat.floor_le (div_nonneg (hx₀ k) hd.le)
    have hrj : x j / d < (f j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hrk : x k / d < (f k : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [he] at hnj hrj
    have habs : |x j / d - x k / d| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hd, div_lt_iff₀ hd, one_mul] at habs
    apply hpack hj hk hne
    exact (cutCoord_conflict (z := a i) (ha₀ j) (haL j) (ha₀ k) (haL k)).mp (Or.inl habs)
  rw [← Finset.card_range ⌊L / d⌋₊]
  exact Finset.card_le_card_of_injOn f (fun j hj => Finset.mem_range.mpr (hf j hj)) hinj

private noncomputable def arcPackings (L d : ℝ) (a : I → ℝ) : Finset (Finset I) :=
  (Finset.univ : Finset I).powerset.filter
    (fun s => (↑s : Set I).Pairwise (fun i j => ¬arcConflict L d (a i) (a j)))

/-- The maximum cardinality of a disjoint subfamily. -/
noncomputable def arcPackingNumber (L d : ℝ) (a : I → ℝ) : ℕ :=
  (arcPackings L d a).sup Finset.card

theorem arcPackingNumber_spec (L d : ℝ) (a : I → ℝ) :
    (∃ s : Finset I, (↑s : Set I).Pairwise (fun i j => ¬arcConflict L d (a i) (a j)) ∧
      s.card = arcPackingNumber L d a) ∧
    ∀ s : Finset I, (↑s : Set I).Pairwise (fun i j => ¬arcConflict L d (a i) (a j)) →
      s.card ≤ arcPackingNumber L d a := by
  have hnon : (arcPackings L d a).Nonempty := ⟨∅, by simp [arcPackings]⟩
  obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup _ hnon Finset.card
  constructor
  · exact ⟨s, (Finset.mem_filter.mp hs).2, he.symm⟩
  · intro s hs
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hs⟩)

end Finite

#print axioms Journal.Planar.line_clique_partition
#print axioms Journal.Planar.arcConflict_iff_intersects
#print axioms Journal.Planar.arc_neighborhood_cliques
#print axioms Journal.Planar.arc_packing_card
#print axioms Journal.Planar.arcPackingNumber_spec

end Journal.Planar
