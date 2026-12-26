import SS3.Model

namespace SS3

variable {G : Type*} [Finite G]

section

variable [AddCommGroup G]

private theorem le_restore_add (H : AddSubgroup G) (R : G → ℕ) (g : G) (x : H) :
    R (g + x.val) ≤ restore H R g := by
  let := Fintype.ofFinite H
  exact Finset.le_sup (f := fun h : H => R (g + h.val)) (Finset.mem_univ x)

theorem le_restore (H : AddSubgroup G) (R : G → ℕ) (g : G) : R g ≤ restore H R g := by
  simpa using le_restore_add H R g 0

theorem restore_le (H : AddSubgroup G) (R : G → ℕ) (g : G) (m : ℕ)
    (h : ∀ x ∈ H, R (g + x) ≤ m) : restore H R g ≤ m := by
  let := Fintype.ofFinite H
  change (Finset.univ : Finset H).sup (fun x : H => R (g + x.val)) ≤ m
  exact Finset.sup_le fun x _ => h x.val x.property

theorem restore_invariant (H : AddSubgroup G) (R : G → ℕ) : Invariant H (restore H R) := by
  intro g h hh
  apply le_antisymm
  · apply restore_le
    intro x hx
    simpa only [add_assoc] using le_restore_add H R g ⟨h + x, H.add_mem hh hx⟩
  · apply restore_le
    intro x hx
    calc
      R (g + x) = R ((g + h) + (-h + x)) := by simp [add_assoc]
      _ ≤ restore H R (g + h) := le_restore_add H R (g + h)
        ⟨-h + x, H.add_mem (H.neg_mem hh) hx⟩

theorem invariant_restore (H K : AddSubgroup G) (R : G → ℕ) (h : Invariant H R) :
    Invariant H (restore K R) := by
  intro g x hx
  have hinv (y : G) : R (y + x) = R y := h y x hx
  simp only [restore, add_right_comm g x, hinv]

end

theorem total_mono {R T : G → ℕ} (h : ∀ g, R g ≤ T g) : total R ≤ total T := by
  let := Fintype.ofFinite G
  rw [total, total, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun g _ => h g

theorem eq_of_total_eq {R T : G → ℕ} (h : ∀ g, R g ≤ T g) (he : total R = total T) : R = T := by
  let := Fintype.ofFinite G
  rw [total, total, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at he
  funext g
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp he g (Finset.mem_univ g)

end SS3
