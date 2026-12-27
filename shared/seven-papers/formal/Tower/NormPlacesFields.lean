import Tower.NormPlacesPackets

open NumberField
namespace Seven.Tower.Norm
open Primes Jacobian
noncomputable section
attribute [local instance] Primes.Data.normNumberField

abbrev finiteLocal (D : Data) (n : ℕ) (d : ℚ) (w : FinitePlace (D.K n)) :=
  (actual D n d).completion (D.stepSign n) (.inr w)

abbrev infiniteLocal (D : Data) (n : ℕ) (d : ℚ) (w : InfinitePlace (D.K n)) :=
  (actual D n d).completion (D.stepSign n) (.inl w)

/-- Completion of a number field at an ideal above p. The two numerical
invariants are those of the ideal in the global field. -/
structure FiniteCompletions (D : Data) where
  integers : ∀ n (w : FinitePlace (D.K n)) (p : ℕ) [Fact p.Prime], overPrime w p →
    ℤ_[p] →+* placeField D n (.inr w)
  degreeOne : ∀ n (w : FinitePlace (D.K n)) (p : ℕ) [Fact p.Prime], overPrime w p →
    (Data.primeZ p).ramificationIdxIn (𝓞 (D.K n)) = 1 → D.residue n p = 1 →
    Nonempty (ℚ_[p] ≃+* placeField D n (.inr w))
  inertia : ∀ n (w : FinitePlace (D.K n)), Subgroup (placeGal D n (.inr w))
  evenUnit : ∀ n (w : FinitePlace (D.K n)) (p : ℕ), p.Prime → p ≠ 2 → overPrime w p →
    D.residue n p = 2 → ∀ t : ℤ, ¬ (p : ℤ) ∣ t →
    IsSquare (localRat D n (.inr w) t)
  unitInertia : ∀ n (w : FinitePlace (D.K n)) (p : ℕ), p.Prime → p ≠ 2 → overPrime w p →
    ∀ t : ℤ, D.radicand n = t → ¬ (p : ℤ) ∣ t →
    ∀ g ∈ inertia n w, D.stepSign n (placeRestrict D n (.inr w) g) = false
  uniformizerInertia : ∀ n (w : FinitePlace (D.K n)) (p : ℕ), p.Prime → p ≠ 2 → overPrime w p →
    (Data.primeZ p).ramificationIdxIn (𝓞 (D.K n)) = 1 →
    ∀ t : ℤ, D.radicand n = t → (p : ℤ) ∣ t → ¬ (p : ℤ)^2 ∣ t →
    ∃ g ∈ inertia n w, D.stepSign n (placeRestrict D n (.inr w) g) = true

theorem split_at_int {D : Data} (C : FiniteCompletions D) {n : ℕ} {d : ℚ}
    {w : FinitePlace (D.K n)} {p : ℕ} [Fact p.Prime] (above : overPrime w p)
    (t : ℤ) (step : D.radicand n = t) (sq : IsSquare (t : ℤ_[p])) :
    (finiteLocal D n d w).Outside := by
  apply actual_split_outside D n d (.inr w)
  change IsSquare (localRat D n (.inr w) (D.radicand n))
  rw [step, (map_intCast (localRat D n (.inr w)) t)]
  have hs := sq.map (C.integers n w p above)
  rw [map_intCast] at hs
  exact hs

theorem split_at_complex {D : Data} {n : ℕ} {d : ℚ} (w : InfinitePlace (D.K n))
    (hw : w.IsComplex) : (infiniteLocal D n d w).Outside := by
  apply actual_split_outside D n d (.inl w)
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  let t : w.Completion := localRat D n (.inl w) (D.radicand n)
  change IsSquare t
  simpa using (IsAlgClosed.isSquare (e t)).map e.symm.toRingHom

theorem first_split_at_finite {D : Data} (C : FiniteCompletions D) {d : ℚ}
    {w : FinitePlace (D.K 0)} {p : ℕ} (above : overPrime w p)
    (fixed : p = 2 ∨ p = 11 ∨ p = 19 ∨ p = 85121) : (finiteLocal D 0 d w).Outside := by
  rcases fixed with rfl | rfl | rfl | rfl
  · let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact split_at_int C above (-79) rfl first_split_at2
  · let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact split_at_int C above (-79) rfl first_split_at11
  · let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    exact split_at_int C above (-79) rfl (old_unit_square (by decide) (-79) 4 (by decide) (by decide))
  · let _ : Fact (Nat.Prime 85121) := ⟨by norm_num⟩
    exact split_at_int C above (-79) rfl (old_unit_square (by decide) (-79) 2658 (by decide) (by decide))

theorem second_split_at_finite {D : Data} (C : FiniteCompletions D) {d : ℚ}
    {w : FinitePlace (D.K 1)} {p : ℕ} (above : overPrime w p) (avoid : ¬ D.good 85121)
    (fixed : p = 3 ∨ p = 11 ∨ p = 71) : (finiteLocal D 1 d w).Outside := by
  have hb : D.radicand 1 = ((-1617299 : ℤ) : ℚ) := by norm_num [Data.radicand]
  rcases fixed with h | rfl | h
  · subst p
    apply actual_split_outside D 1 d (.inr w)
    change IsSquare (localRat D 1 (.inr w) (D.radicand 1))
    rw [hb]
    exact C.evenUnit _ _ _ (by decide) (by decide) above (D.inert_old avoid 3 (.inl rfl)).1 _ (by decide)
  · let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact split_at_int C above (-1617299) hb second_split_at11
  · subst p
    apply actual_split_outside D 1 d (.inr w)
    change IsSquare (localRat D 1 (.inr w) (D.radicand 1))
    rw [hb]
    exact C.evenUnit _ _ _ (by decide) (by decide) above (D.inert_old avoid 71 (.inr rfl)).1 _ (by decide)

section
open Seven.Tower.Uniform SignAction
variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
  {B : FieldInputs N} {F : PrimeFamily B}

theorem packet_square_at_place (C : FiniteCompletions F.D) (matchC : ConductorMatches F)
    (n : ℕ) {w : FinitePlace (F.D.K n)} {p : ℕ} (above : overPrime w p)
    (s : Finset ℕ) (old : p = 2 ∨ p = 3 ∨ p = 11 ∨ p = 19 ∨ p = 71 ∨ p = 79) :
    IsSquare (localRat F.D n (.inr w) (packet F.D s)) := by
  rw [← integralPacket_cast]
  rcases old with rfl | old
  · let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact square_of_padic_int F.D n (.inr w) (C.integers n w 2 above) (matchC.square_two s)
  · have hp : p.Prime := by rcases old with rfl|rfl|rfl|rfl|rfl <;> decide
    let _ : Fact p.Prime := ⟨hp⟩
    exact square_of_padic_int F.D n (.inr w) (C.integers n w p above) (matchC.square_odd s old)

theorem higher_split_at_bad (C : FiniteCompletions F.D) (matchC : ConductorMatches F)
    (j : ℕ) {d : ℚ} {w : FinitePlace (F.D.K (j+2))} {p : ℕ}
    (above : overPrime w p) (bad : p ∈ oldBad) : (finiteLocal F.D (j+2) d w).Outside := by
  apply actual_split_outside F.D (j+2) d (.inr w)
  change IsSquare (localRat F.D (j+2) (.inr w) (F.D.radicand (j+2)))
  have step : F.D.radicand (j+2) = packet F.D {j} := by simp [packet]
  rw [step]
  apply packet_square_at_place C matchC _ above _
  simp only [oldBad,Finset.mem_insert,Finset.mem_singleton] at bad
  tauto

end
end
#print axioms first_split_at_finite
#print axioms second_split_at_finite
#print axioms packet_square_at_place
#print axioms higher_split_at_bad
end Seven.Tower.Norm
