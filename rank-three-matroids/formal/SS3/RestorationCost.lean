import SS3.Restore
import SS3.Divisor

/-! Bounds and composition laws for restoration by subgroup translations. -/

open scoped BigOperators

namespace SS3

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Each input increment can contribute to at most one term per subgroup element. -/
theorem total_restore_lipschitz (J : AddSubgroup G) (R T : G → ℕ)
    (h : ∀ g, R g ≤ T g) :
    total (restore J T) ≤ total (restore J R) + Nat.card J * (total T - total R) := by
  let : Fintype G := Fintype.ofFinite G
  let : Fintype J := Fintype.ofFinite J
  let Δ (g : G) := T g - R g
  have hlocal (g : G) : restore J T g ≤ restore J R g + ∑ j : J, Δ (g + j.val) := by
    apply restore_le
    intro j hj
    have hR : R (g + j) ≤ restore J R g :=
      (le_restore J R (g + j)).trans_eq (restore_invariant J R g j hj)
    have hΔ : Δ (g + j) ≤ ∑ t : J, Δ (g + t.val) :=
      Finset.single_le_sum (fun t _ => Nat.zero_le (Δ (g + t.val)))
        (Finset.mem_univ (⟨j, hj⟩ : J))
    calc
      T (g + j) = R (g + j) + Δ (g + j) := (Nat.add_sub_of_le (h _)).symm
      _ ≤ restore J R g + ∑ t : J, Δ (g + t.val) := Nat.add_le_add hR hΔ
  have hΔ_total : (∑ g : G, Δ g) = total T - total R := by
    simp only [Δ, total, finsum_eq_sum_of_fintype]
    exact Finset.sum_tsub_distrib _ (fun g _ => h g)
  have hshift (j : J) : (∑ g : G, Δ (g + j.val)) = ∑ g : G, Δ g :=
    Equiv.sum_comp (Equiv.addRight j.val) Δ
  have hdouble_sum : (∑ g : G, ∑ j : J, Δ (g + j.val)) =
      Nat.card J * (total T - total R) := by
    rw [Finset.sum_comm]
    simp_rw [hshift, hΔ_total]
    simp [Nat.card_eq_fintype_card]
  calc
    total (restore J T) ≤ total (fun g => restore J R g + ∑ j : J, Δ (g + j.val)) :=
      total_mono hlocal
    _ = total (restore J R) + ∑ g : G, ∑ j : J, Δ (g + j.val) := by
      simp only [total, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
    _ = _ := by rw [hdouble_sum]

/-- Restoring over the join is the same as restoring over `X` and then over `J`. -/
theorem restore_sup_eq (J X : AddSubgroup G) (R : G → ℕ) :
    restore (J ⊔ X) R = restore J (restore X R) := by
  have hinv : Invariant (J ⊔ X) (restore J (restore X R)) :=
    invariant_sup J X _ (restore_invariant J _)
      (invariant_restore X J _ (restore_invariant X R))
  funext g
  apply le_antisymm
  · apply restore_le
    intro t ht
    calc
      R (g + t) ≤ restore X R (g + t) := le_restore X R _
      _ ≤ restore J (restore X R) (g + t) := le_restore J _ _
      _ = restore J (restore X R) g := hinv g t ht
  · apply restore_le
    intro j hj
    apply restore_le
    intro x hx
    calc
      R ((g + j) + x) ≤ restore (J ⊔ X) R ((g + j) + x) := le_restore (J ⊔ X) R _
      _ = restore (J ⊔ X) R g := by
        rw [add_assoc]
        exact restore_invariant (J ⊔ X) R g (j + x) (AddSubgroup.add_mem_sup hj hx)

end SS3
