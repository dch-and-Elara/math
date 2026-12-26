import SS3.Envelope
import SS3.Shift
import SS3.Inside
import SS3.Divisor

/-! Excluding an actual period of order two by filling a single hole.
The two relevant cardinalities are both multiples of the order of the join,
but their positive difference is strictly less than that order. -/
open Set Journal.Weights
namespace SS3

variable {E G : Type*} [AddCommGroup G] [Finite G] [Finite E]
variable {M : Matroid E} {W : E → Set G} {X J : AddSubgroup G}

theorem no_gap_between_multiples {a b k : ℕ} (ha : k ∣ a) (hb : k ∣ b)
    (hlt : a < b) (hub : b < a + k) : False := by
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hb ha)
  omega

/-- A single point outside the core forces the rank profile to be invariant
when the local period has order two. Filling its partner contradicts a second local. -/
theorem Bad.no_order_two (hb : Bad M W) (hX : Actual M W X) (h2 : Nat.card X = 2) :
    False := by
  let S := sums M W
  let R := profile M W
  have hpos := partialMass_pos S X hb.aper (hb.order_gt_one hX)
  have hup : partialMass S X + 3 ≤ 2 * Nat.card X := hb.partial_bound hX
  have h1 : partialMass S X = 1 := by omega
  have hex : 2 * Nat.card X ≤ partialMass S X + 3 := by omega
  have hinv : Invariant X R := (hb.exact_of_extreme hX hex).1
  obtain ⟨z,hz⟩ := (partialMass_eq_one_iff _ _).mp h1
  have hmem : z ∈ S \ core X S := hz.symm ▸ Set.mem_singleton z
  obtain ⟨J,hJ,hzJ⟩ := every_sum_covered hb hmem.1
  have hn : ¬ X ≤ J := fun h => hmem.2 (core_antitone S h hzJ)
  obtain ⟨y,_,hX',hcount,homit⟩ := core_insert_of_unique_partial S X J h2 z hz hzJ
  have hcard := two_dvd_sup_order X J h2 hn
  have hdiv := card_dvd_of_periods (X ⊔ J) (core J (insert y S))
    (sup_le (core_preserves_periods _ _ _ hX') (le_periods_core _ _))
  have hd := invariant_dvd (X ⊔ J) (restore J R)
    (invariant_sup X J _ (invariant_restore _ _ R hinv) (restore_invariant J R))
  have hsum : S.ncard + 3 ≤ total (restore J R) :=
    hb.total_excess.trans (total_mono (le_restore J R))
  have henv : total (restore J R) ≤ (core J S).ncard + 2 * Nat.card J := hb.envelope hJ
  have hsplit : partialMass S J + (core J S).ncard = S.ncard :=
    ncard_sdiff_add_ncard_of_subset (core_subset J S)
  apply no_gap_between_multiples hdiv hd <;> omega

theorem Bad.order_ge_three (hb : Bad M W) (hX : Actual M W X) :
    3 ≤ Nat.card X := by
  have h := hb.order_gt_one hX
  exact Nat.le_of_not_gt fun hh => hb.no_order_two hX (by omega)

end SS3
