import Tower.NormPlacesFields
import Tower.SplitPlaces
import Mathlib.NumberTheory.Padics.RingHoms

open NumberField
namespace Seven.Tower.Norm
open Primes Jacobian
noncomputable section
attribute [local instance] Primes.Data.normNumberField

theorem sign_of_nonsquare {D : Data} {n : ℕ} (v : D.AllPlaces n)
    (h : ¬ IsSquare (localRat D n v (D.radicand n))) :
    ∃ g, D.stepSign n (placeRestrict D n v g) = true := by
  classical
  let _ : CharZero (placeField D n v) := charZero_of_injective_algebraMap
    (algebraMap (D.K n) (placeField D n v)).injective
  by_contra no
  let z := placeIncl D n v (D.radical n)
  have fix (g : placeGal D n v) : g z = z := by
    have e : D.stepSign n (placeRestrict D n v g) = false :=
      Bool.eq_false_iff.mpr (fun h => no ⟨g,h⟩)
    have a := D.sign_action n (placeRestrict D n v g)
    rw [e] at a
    change g (placeIncl D n v (D.radical n)) = placeIncl D n v (D.radical n)
    rw [← place_commutes]
    exact congrArg (placeIncl D n v) a
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr fix
  apply h
  refine ⟨x,?_⟩
  apply (algebraMap (placeField D n v) (placeClosure D n v)).injective
  rw [map_mul,hx,← sq]
  change _ = (placeIncl D n v (D.radical n))^2
  rw [← map_pow,D.sq_radical,IsScalarTower.algebraMap_apply ℚ (D.K n) Data.L,
    AlgHom.commutes,IsScalarTower.algebraMap_apply (D.K n) (placeField D n v)]
  rfl

theorem rational_real {D : Data} (avoid : ¬ D.good 85121) (w : InfinitePlace (D.K 0)) :
    w.IsReal := by
  classical
  have rank : Module.finrank ℚ (D.K 0) = 1 := by simpa using (D.tower avoid).2.1 0
  have nc := InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one rank
  by_contra he
  have h : Nonempty {w : InfinitePlace (D.K 0) // w.IsComplex} :=
    ⟨⟨w,InfinitePlace.not_isReal_iff_isComplex.mp he⟩⟩
  let _ := h
  exact (Fintype.card_pos (α := {w : InfinitePlace (D.K 0) // w.IsComplex})).ne' nc

theorem first_other_real {D : Data} (avoid : ¬ D.good 85121) (w : InfinitePlace (D.K 0)) :
    ∃ g, D.stepSign 0 (placeRestrict D 0 (.inl w) g) = true := by
  apply sign_of_nonsquare
  intro h
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal (rational_real avoid w)
  have hs := h.map e.toRingHom
  have hc : e (localRat D 0 (.inl w) (D.radicand 0)) = (-79 : ℝ) := by
    change (e.toRingHom.comp (localRat D 0 (.inl w))) (D.radicand 0) = _
    rw [show D.radicand 0 = -79 from rfl,map_neg,map_ofNat]
  change IsSquare (e (localRat D 0 (.inl w) (D.radicand 0))) at hs
  rw [hc,Real.isSquare_iff] at hs
  norm_num at hs

theorem finite_nonsquare {D : Data} (C : FiniteCompletions D) {n p : ℕ} [Fact p.Prime]
    {w : FinitePlace (D.K n)} (above : overPrime w p)
    (e : (Data.primeZ p).ramificationIdxIn (𝓞 (D.K n)) = 1) (f : D.residue n p = 1)
    (r : ℤ) (step : D.radicand n = r) (ns : ¬ IsSquare (r : ℚ_[p])) :
    ∃ g, D.stepSign n (placeRestrict D n (.inr w) g) = true := by
  obtain ⟨eq⟩ := C.degreeOne n w p above e f
  apply sign_of_nonsquare
  intro hs
  rw [step,map_intCast (localRat D n (.inr w)) r] at hs
  have he := hs.map eq.symm.toRingHom
  rw [map_intCast eq.symm.toRingHom] at he
  exact ns he

theorem second_dyadic_nonsquare : ¬ IsSquare (-1617299 : @Padic 2 ⟨by decide⟩) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  rintro ⟨x,hx⟩
  have h0 := PadicInt.norm_le_one (-1617299 : ℤ_[2])
  have hle : ‖x‖^2 ≤ 1 := by
    rw [← norm_pow,sq,← hx]
    exact h0
  have hxle : ‖x‖ ≤ 1 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < ‖x‖+1 by linarith)]
  let y : ℤ_[2] := ⟨x,hxle⟩
  have eq : (-1617299 : ℤ_[2]) = y*y := Subtype.ext hx
  let f : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3
  have h := congrArg f eq
  rw [map_neg,map_ofNat,map_mul] at h
  have hn : ∀ z : ZMod 8, (-1617299 : ZMod 8) ≠ z*z := by decide
  exact hn (f y) h

private theorem first_residue_three : ∀ x : ZMod 3, x^2 ≠ ((-79:ℤ) : ZMod 3) := by decide +kernel
private theorem first_residue_seventyone : ∀ x : ZMod 71, x^2 ≠ ((-79:ℤ) : ZMod 71) := by decide +kernel

theorem first_other_odd {D : Data} (C : FiniteCompletions D) (avoid : ¬ D.good 85121)
    {p : ℕ} {w : FinitePlace (D.K 0)} (above : overPrime w p) (hp : p = 3 ∨ p = 71) :
    ∃ g, D.stepSign 0 (placeRestrict D 0 (.inr w) g) = true := by
  have prime : p.Prime := by rcases hp with rfl|rfl <;> decide
  let _ : Fact p.Prime := ⟨prime⟩
  have rat := D.rational_places avoid p prime
  apply finite_nonsquare C above rat.2.1 rat.2.2 (-79) rfl
  apply Seven.Tower.Seed.inertAt
  rcases hp with rfl|rfl
  · exact first_residue_three
  · exact first_residue_seventyone

theorem first_other_79 {D : Data} (C : FiniteCompletions D) (avoid : ¬ D.good 85121)
    {w : FinitePlace (D.K 0)} (above : overPrime w 79) :
    ∃ g, D.stepSign 0 (placeRestrict D 0 (.inr w) g) = true := by
  have hp : Nat.Prime 79 := by decide
  have ⟨g,_,hg⟩ := C.uniformizerInertia 0 w 79 hp (by decide) above
    (D.rational_places avoid 79 hp).2.1 (-79) rfl (by decide) (by decide)
  exact ⟨g,hg⟩

theorem second_other_fixed {D : Data} (C : FiniteCompletions D) (avoid : ¬ D.good 85121)
    {p : ℕ} {w : FinitePlace (D.K 1)} (above : overPrime w p) (hp : p = 19 ∨ p = 85121) :
    ∃ g, D.stepSign 1 (placeRestrict D 1 (.inr w) g) = true := by
  have prime : p.Prime := by rcases hp with rfl|rfl <;> norm_num
  have hb : D.radicand 1 = ((-1617299 : ℤ) : ℚ) := by norm_num [Data.radicand]
  have d1 : (p : ℤ) ∣ (-1617299 : ℤ) := by rcases hp with rfl|rfl <;> decide
  have d2 : ¬ (p : ℤ)^2 ∣ (-1617299 : ℤ) := by rcases hp with rfl|rfl <;> decide
  obtain ⟨g,_,hg⟩ := C.uniformizerInertia 1 w p prime (by omega) above
    (D.base_split avoid _ hp).1 (-1617299) hb d1 d2
  exact ⟨g,hg⟩

theorem second_other_two {D : Data} (C : FiniteCompletions D) (avoid : ¬ D.good 85121)
    {w : FinitePlace (D.K 1)} (above : overPrime w 2) :
    ∃ g, D.stepSign 1 (placeRestrict D 1 (.inr w) g) = true := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨e,f⟩ := second_degree_one avoid (.inl rfl : (2:ℕ) = 2 ∨ _)
  exact finite_nonsquare C above e f (-1617299) (by norm_num [Data.radicand]) second_dyadic_nonsquare

end
#print axioms sign_of_nonsquare
#print axioms first_other_real
#print axioms first_other_odd
#print axioms second_other_two
end Seven.Tower.Norm
