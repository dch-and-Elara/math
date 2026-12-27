import Tower.NormPlacesKummer

open NumberField
namespace Seven.Tower.Norm
open Primes Jacobian Seven.Descent Seven.Descent.Global Seven.Tower.Uniform SignAction Finset
noncomputable section
attribute [local instance] Primes.Data.normNumberField
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
  {B : FieldInputs N} (F : PrimeFamily B) (C : FiniteCompletions F.D) (R : RationalKummerRules F.D)

private theorem transport_first (s : Finset ℕ) (b : Bool) (v : F.D.AllPlaces 0)
    {p : ℕ} {r : Row} (H : SeedPair p r) (sq : IsSquare (localRat F.D 0 v (packet F.D s)))
    (h : H.Applicable ((actual F.D 0 (firstSeedParam b)).completion (F.D.stepSign 0) v)) :
    H.Applicable ((actual F.D 0 (firstTwist F.D s b)).completion (F.D.stepSign 0) v) := by
  have he : firstTwist F.D s b = (firstSeedParam b : ℚ)*packet F.D s := by
    cases b <;> norm_num [firstTwist,firstSeedParam,Data.radicand,mul_comm]
  rw [he]
  exact applicable_square_twist F.D 0 v (Int.cast_ne_zero.mpr (first_seed_ne b))
    (Curves.packet_ne F.D s) sq H h

include R in
theorem first_real_row (s : Finset ℕ) (b : Bool) (w : InfinitePlace (F.D.K 0)) :
    (firstReal b).Applicable (infiniteLocal F.D 0 (firstTwist F.D s b) w) := by
  let M := R.chart 0 0 (.inl w) ⟨rfl,rational_real F.avoid w⟩ (.inl rfl) (firstSeedParam b) (-79)
    (first_seed_ne b) (by decide) rfl (first_other_real F.avoid w)
  apply transport_first F s b (.inl w)
  · exact square_at_infinite F.D 0 w (by rw [← integralPacket_cast]; positivity)
  · cases b
    · exact M.archived (firstReal false) rfl rfl
    · exact M.archived (firstReal true) rfl rfl

include C R in
theorem first_odd_row (matchC : ConductorMatches F) (s : Finset ℕ) (b : Bool)
    {p : ℕ} {w : FinitePlace (F.D.K 0)} (above : overPrime w p)
    (h : p = 3 ∨ p = 71 ∨ p = 79) :
    (match p with
     | 3 => (firstAt3 b).Applicable (finiteLocal F.D 0 (firstTwist F.D s b) w)
     | 71 => (firstAt71 b).Applicable (finiteLocal F.D 0 (firstTwist F.D s b) w)
     | _ => (firstAt79 b).Applicable (finiteLocal F.D 0 (firstTwist F.D s b) w)) := by
  have prime : p.Prime := by rcases h with rfl|rfl|rfl <;> decide
  have bounds := F.D.rational_places F.avoid p prime
  have rat : RationalPlace F.D 0 p (.inr w) := ⟨prime,above,bounds.2.1,bounds.2.2⟩
  have old : p ∈ support := by rcases h with rfl|rfl|rfl <;> decide
  have nz : ∃ g, F.D.stepSign 0 (placeRestrict F.D 0 (.inr w) g) = true := by
    rcases h with h|h|h
    · exact first_other_odd C F.avoid above (.inl h)
    · exact first_other_odd C F.avoid above (.inr h)
    · subst p; exact first_other_79 C F.avoid above
  let M := R.chart 0 p (.inr w) rat (.inr old) (firstSeedParam b) (-79)
    (first_seed_ne b) (by decide) rfl nz
  have sq := packet_square_at_place C matchC 0 above s (by tauto)
  rcases h with rfl|rfl|rfl
  · apply transport_first F s b (.inr w) _ sq
    cases b
    · exact M.archived (firstAt3 false) rfl rfl
    · exact M.archived (firstAt3 true) rfl rfl
  · apply transport_first F s b (.inr w) _ sq
    cases b
    · exact M.archived (firstAt71 false) rfl rfl
    · exact M.archived (firstAt71 true) rfl rfl
  · exact transport_first F s b (.inr w) _ sq (first_seed79 b M)

private theorem transport_second {p : ℕ} {r : Row} (H : SeedPair p r) (s : Finset ℕ)
    (w : FinitePlace (F.D.K 1)) (sq : IsSquare (localRat F.D 1 (.inr w) (packet F.D s)))
    (h : H.Applicable (finiteLocal F.D 1 1 w)) : H.Applicable (finiteLocal F.D 1 (packet F.D s) w) := by
  simpa only [one_mul] using applicable_square_twist F.D 1 (.inr w) one_ne_zero
    (Curves.packet_ne F.D s) sq H h

include C R in
theorem second_dyadic_row (matchC : ConductorMatches F) (s : Finset ℕ)
    {w : FinitePlace (F.D.K 1)} (above : overPrime w 2) :
    secondDyadic.Applicable (finiteLocal F.D 1 (packet F.D s) w) := by
  have rat : RationalPlace F.D 1 2 (.inr w) :=
    ⟨Nat.prime_two,above,second_degree_one F.avoid (.inl rfl)⟩
  let M := R.chart 1 2 (.inr w) rat (.inr (by decide)) 1 (-1617299) (by decide) (by decide)
    (by norm_num [Data.radicand]) (second_other_two C F.avoid above)
  exact transport_second F _ s w (packet_square_at_place C matchC 1 above s (.inl rfl))
    (M.archived secondDyadic rfl rfl)

include C R in
theorem second_row19 (matchC : ConductorMatches F) (s : Finset ℕ)
    {w : FinitePlace (F.D.K 1)} (above : overPrime w 19) :
    secondAt19.Applicable (finiteLocal F.D 1 (packet F.D s) w) := by
  have rat : RationalPlace F.D 1 19 (.inr w) :=
    ⟨by decide,above,second_degree_one F.avoid (.inr (.inr (.inl rfl)))⟩
  let M := R.chart 1 19 (.inr w) rat (.inr (by decide)) 1 (-1617299) (by decide) (by decide)
    (by norm_num [Data.radicand]) (second_other_fixed C F.avoid above (.inl rfl))
  exact transport_second F _ s w
    (packet_square_at_place C matchC 1 above s (.inr (.inr (.inr (.inl rfl)))))
    (second_seed19 M)

include C R in
theorem second_row85121 (s : Finset ℕ) {w : FinitePlace (F.D.K 1)} (above : overPrime w 85121) :
    secondAt85121.Applicable (finiteLocal F.D 1 (packet F.D s) w) := by
  have rat : RationalPlace F.D 1 85121 (.inr w) :=
    ⟨by norm_num,above,second_degree_one F.avoid (.inr (.inr (.inr rfl)))⟩
  have nz := second_other_fixed C F.avoid above (.inr rfl)
  have h : F.D.radicand 1 = ((-1617299 : ℤ) : ℚ) := by norm_num [Data.radicand]
  let M₀ := R.chart 1 85121 (.inr w) rat (.inr (by decide)) 1 (-1617299) (by decide) (by decide) h nz
  let M := R.chart 1 85121 (.inr w) rat (.inr (by decide)) (integralPacket F.D s) (-1617299)
    (by exact_mod_cast (integralPacket_pos F.D s).ne') (by decide) h nz
  rw [← integralPacket_cast]
  exact second_seed85121 (packet_unit_at85121 F.D F.avoid s) M M₀

end
#print axioms first_real_row
#print axioms first_odd_row
#print axioms second_dyadic_row
#print axioms second_row19
#print axioms second_row85121
end Seven.Tower.Norm
