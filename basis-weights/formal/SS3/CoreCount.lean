import SS3.OnePartial
import SS3.Restore

open Set
open scoped Classical

namespace SS3

variable {G : Type*} [AddCommGroup G]

/-- The number of points of `C` in the `J`-coset through `g`. -/
noncomputable def columnCount (J : AddSubgroup G) (C : Set G) (g : G) : ℕ :=
  (C ∩ orbit J g).ncard

variable [Finite G]

omit [AddCommGroup G] in
private theorem total_const_on (B : Set G) (i : ℕ) :
    total (fun g => if g ∈ B then i else 0) = i * B.ncard := by
  let : Fintype G := Fintype.ofFinite G
  have h (g : G) : (if g ∈ B then i else 0) = i * (if g ∈ B then 1 else 0) := by
    by_cases hg : g ∈ B <;> simp [hg]
  unfold total
  simp_rw [h]
  rw [finsum_eq_sum_of_fintype, ← Finset.mul_sum, ← finsum_eq_sum_of_fintype, finsum_mem]

/-- Each point of `C` contributes once for every choice of centre in its coset. -/
theorem total_columnCount (J : AddSubgroup G) (C : Set G) :
    total (columnCount J C) = Nat.card J * C.ncard := by
  let : Fintype G := Fintype.ofFinite G
  let a (g c : G) : ℕ := if c ∈ C ∩ orbit J g then 1 else 0
  have hrow (g : G) : (∑ c : G, a g c) = columnCount J C g := by
    rw [← finsum_eq_sum_of_fintype, columnCount, ← finsum_mem]
    apply finsum_congr
    intro c
    by_cases hc : c ∈ C ∩ orbit J g
    · simp only [a, ite_eq_left hc]
    · simp only [a, ite_eq_right hc]
  have hcol (c : G) : (∑ g : G, a g c) = if c ∈ C then Nat.card J else 0 := by
    by_cases hc : c ∈ C
    · have hsymm (g : G) : c ∈ orbit J g ↔ g ∈ orbit J c := by
        rw [mem_orbit_iff_quotient_eq, mem_orbit_iff_quotient_eq, eq_comm]
      simp only [a, Set.mem_inter_iff, hc, true_and, hsymm, ite_true]
      rw [← finsum_eq_sum_of_fintype]
      exact (finsum_mem (orbit J c)).trans (ncard_orbit J c)
    · simp [a, hc]
  calc
    total (columnCount J C) = ∑ g : G, ∑ c : G, a g c := by
      rw [total, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun g _ => (hrow g).symm
    _ = ∑ c : G, ∑ g : G, a g c := Finset.sum_comm
    _ = ∑ c : G, if c ∈ C then Nat.card J else 0 :=
      Finset.sum_congr rfl fun c _ => hcol c
    _ = Nat.card J * C.ncard := by
      rw [← finsum_eq_sum_of_fintype]
      exact total_const_on C (Nat.card J)

/-- When the lower bound accounts for the entire total, it is attained at every
point of `B`. -/
theorem columnCount_of_eq (J : AddSubgroup G) (C B : Set G) (i : ℕ)
    (hle : ∀ g ∈ B, i ≤ columnCount J C g)
    (heq : i * B.ncard = Nat.card J * C.ncard) : ∀ g ∈ B, columnCount J C g = i := by
  let R (g : G) : ℕ := if g ∈ B then i else 0
  have hmono (g : G) : R g ≤ columnCount J C g := by
    by_cases hg : g ∈ B
    · simpa only [R, ite_eq_left hg] using hle g hg
    · simp [R, hg]
  have ht : total R = total (columnCount J C) :=
    (total_const_on B i).trans (heq.trans (total_columnCount J C).symm)
  intro g hg
  simpa only [R, ite_eq_left hg] using (congrFun (eq_of_total_eq hmono ht) g).symm

end SS3
