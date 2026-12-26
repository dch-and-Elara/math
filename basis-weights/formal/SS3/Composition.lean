import SS3.Restore
import SS3.Divisor

namespace SS3

variable {G : Type*} [Finite G] [AddCommGroup G]

private theorem restore_attained (H : AddSubgroup G) (R : G → ℕ) (g : G) :
    ∃ x : H, restore H R g = R (g + x.val) := by
  let := Fintype.ofFinite H
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨0, Finset.mem_univ 0⟩ (fun x : H => R (g + x.val))
  exact ⟨x, hx⟩

private theorem le_restore_shift (H : AddSubgroup G) (R : G → ℕ) (g x : G) (hx : x ∈ H) :
    R (g + x) ≤ restore H R g :=
  (le_restore H R (g + x)).trans_eq (restore_invariant H R g x hx)

/-- A maximizing pair supplies one witness in the `X`-coset for each element of `X ⊓ J`. -/
private theorem card_inf_mul_restore_sub_le_sum (X J : AddSubgroup G) (R : G → ℕ) (g : G) :
    let := Fintype.ofFinite X
    Nat.card (X ⊓ J : AddSubgroup G) * (restore J (restore X R) g - restore X R g) ≤
      ∑ x : X, (restore J R (g + x.val) - R (g + x.val)) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite (X ⊓ J : AddSubgroup G)
  obtain ⟨j, hj⟩ := restore_attained J (restore X R) g
  obtain ⟨x, hx⟩ := restore_attained X R (g + j.val)
  let e : (X ⊓ J : AddSubgroup G) ↪ X :=
    ⟨fun k => ⟨x.val + k.val, X.add_mem x.property k.property.1⟩,
      fun a b hab => Subtype.ext (add_left_cancel (congrArg Subtype.val hab))⟩
  let inc := restore J (restore X R) g - restore X R g
  let d (y : X) := restore J R (g + y.val) - R (g + y.val)
  have hwitness (k : (X ⊓ J : AddSubgroup G)) : inc ≤ d (e k) := by
    have hshift : (g + (e k).val) + (j.val - k.val) = (g + j.val) + x.val := by
      change (g + (x.val + k.val)) + (j.val - k.val) = _
      abel
    have hmax := le_restore_shift J R (g + (e k).val) (j.val - k.val)
      (J.sub_mem j.property k.property.2)
    rw [hshift, ← hx, ← hj] at hmax
    exact tsub_le_tsub hmax (le_restore_shift X R g (e k).val (e k).property)
  change Nat.card (X ⊓ J : AddSubgroup G) * inc ≤ ∑ y : X, d y
  calc
    _ = ∑ _ : (X ⊓ J : AddSubgroup G), inc := by
      rw [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
    _ ≤ ∑ y : X, d y := Finset.sum_le_sum_of_injOn e e.injective.injOn
      (Finset.subset_univ _) (fun k _ => hwitness k) (fun y _ _ => Nat.zero_le (d y))

private theorem sum_restore_sub [Fintype G] (H : AddSubgroup G) (R : G → ℕ) :
    (∑ g : G, (restore H R g - R g)) = total (restore H R) - total R := by
  rw [Finset.sum_tsub_distrib _ (fun g _ => le_restore H R g)]
  simp only [total, finsum_eq_sum_of_fintype]

/-- The cost of `J`-restoration after `X`-restoration is bounded by the original
`J`-restoration cost multiplied by the index of `X ⊓ J` in `X`. -/
theorem total_restore_cost (X J : AddSubgroup G) (R : G → ℕ) (n : ℕ)
    (hn : Nat.card X = n * Nat.card (X ⊓ J : AddSubgroup G)) :
    total (restore J (restore X R)) ≤ total (restore X R) +
      n * (total (restore J R) - total R) := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite X
  let inc (g : G) := restore J (restore X R) g - restore X R g
  let d (g : G) := restore J R g - R g
  have hshift (x : X) : (∑ g : G, d (g + x.val)) = ∑ g : G, d g :=
    Fintype.sum_equiv (Equiv.addRight x.val) _ _ (fun _ => rfl)
  have hcost : Nat.card (X ⊓ J : AddSubgroup G) * (∑ g : G, inc g) ≤
      Nat.card X * (∑ g : G, d g) := calc
    _ = ∑ g : G, Nat.card (X ⊓ J : AddSubgroup G) * inc g := by rw [Finset.mul_sum]
    _ ≤ ∑ g : G, ∑ x : X, d (g + x.val) :=
      Finset.sum_le_sum fun g _ => card_inf_mul_restore_sub_le_sum X J R g
    _ = ∑ x : X, ∑ g : G, d (g + x.val) := Finset.sum_comm
    _ = _ := by simp [hshift, Nat.card_eq_fintype_card]
  change Nat.card (X ⊓ J : AddSubgroup G) *
      (∑ g : G, (restore J (restore X R) g - restore X R g)) ≤
    Nat.card X * (∑ g : G, (restore J R g - R g)) at hcost
  rw [sum_restore_sub, sum_restore_sub, hn,
    Nat.mul_comm n (Nat.card (X ⊓ J : AddSubgroup G)), Nat.mul_assoc] at hcost
  exact Nat.sub_le_iff_le_add'.mp (Nat.le_of_mul_le_mul_left hcost Nat.card_pos)

end SS3
