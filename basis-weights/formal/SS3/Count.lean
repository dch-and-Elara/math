import SS3.Defs
import Mathlib.GroupTheory.Coset.Card

open Set Journal.Weights
open scoped Classical

namespace SS3

variable {G : Type*}

/-- The sum of the indicator of a set in a finite type is its cardinality. -/
theorem finsum_mem [Finite G] (S : Set G) :
    (∑ᶠ g : G, (if g ∈ S then 1 else 0 : ℕ)) = S.ncard := by
  let hs : S.Finite := Set.toFinite S
  have hSupport : Function.support (fun g : G => (if g ∈ S then 1 else 0 : ℕ)) ⊆
      (hs.toFinset : Set G) := by
    intro g hg
    apply hs.mem_toFinset.mpr
    by_contra h
    exact hg (ite_eq_right h)
  rw [finsum_eq_sum_of_support_subset _ hSupport, Set.ncard_eq_toFinset_card _ hs]
  rw [Finset.sum_const_nat (m := 1) (fun g hg => ite_eq_left (hs.mem_toFinset.mp hg)), Nat.mul_one]

variable [AddCommGroup G]

/-- Pulling a function back from the quotient counts its value once per element of each coset. -/
theorem finsum_quotient [Finite G] (H : AddSubgroup G) (a : G ⧸ H → ℕ) :
    (∑ᶠ g : G, a (QuotientAddGroup.mk' H g)) = Nat.card H * (∑ᶠ x : G ⧸ H, a x) := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  let := Fintype.ofFinite (G ⧸ H)
  let e : G ≃ H × (G ⧸ H) :=
    (Equiv.Set.univ G).symm.trans
      ((QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H Set.univ).trans
        (Equiv.prodCongr (Equiv.refl H) (Equiv.Set.univ (G ⧸ H))))
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  calc
    (∑ g : G, a (QuotientAddGroup.mk' H g)) = ∑ p : H × (G ⧸ H), a p.2 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = Nat.card H * (∑ x : G ⧸ H, a x) := by
      rw [Fintype.sum_prod_type]
      simp [Nat.card_eq_fintype_card]

/-- The union of the cosets of `H` contained in `S`. -/
def core (H : AddSubgroup G) (S : Set G) : Set G :=
  {g | ∀ h ∈ H, g + h ∈ S}

theorem core_subset (H : AddSubgroup G) (S : Set G) : core H S ⊆ S := by
  intro g hg
  simpa only [add_zero] using hg 0 H.zero_mem

theorem le_periods_core (H : AddSubgroup G) (S : Set G) : H ≤ periods (core H S) := by
  intro h hh
  apply mem_periods.mpr
  intro g
  constructor
  · intro hg k hk
    simpa [add_assoc] using hg (-h + k) (H.add_mem (H.neg_mem hh) hk)
  · intro hg k hk
    simpa only [add_assoc] using hg (h + k) (H.add_mem hh hk)

theorem subset_core {H : AddSubgroup G} {S T : Set G} (hTS : T ⊆ S) (hT : H ≤ periods T) :
    T ⊆ core H S := by
  intro g hg h hh
  exact hTS ((mem_periods.mp (hT hh) g).mpr hg)

/-- The core is the greatest subset of `S` invariant under translation by `H`. -/
theorem core_isGreatest (H : AddSubgroup G) (S : Set G) :
    IsGreatest {T : Set G | T ⊆ S ∧ H ≤ periods T} (core H S) :=
  ⟨⟨core_subset H S, le_periods_core H S⟩, fun _ hT => subset_core hT.1 hT.2⟩

/-- The cardinality of the core is the coset size times the number of its occupied cosets. -/
theorem ncard_core_eq (H : AddSubgroup G) (S : Set G) :
    (core H S).ncard = Nat.card H * ((QuotientAddGroup.mk' H) '' core H S).ncard := by
  let q := QuotientAddGroup.mk' H
  let T := q '' core H S
  have hpre : q ⁻¹' T = core H S := by
    ext g
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨h, hh, rfl⟩ := (QuotientAddGroup.mk'_eq_mk' H).mp he
      exact (mem_periods.mp (le_periods_core H S hh) x).mpr hx
    · intro hg
      exact ⟨g, hg, rfl⟩
  calc
    (core H S).ncard = (q ⁻¹' T).ncard := congrArg Set.ncard hpre.symm
    _ = Nat.card H * T.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq T, ← Nat.card_prod]
      exact Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H T)

theorem card_dvd_ncard_core (H : AddSubgroup G) (S : Set G) :
    Nat.card H ∣ (core H S).ncard :=
  ⟨_, ncard_core_eq H S⟩

end SS3
