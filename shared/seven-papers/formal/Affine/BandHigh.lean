import Affine.BandOdd
import Affine.BandBinary
open Finset Matrix
open scoped BigOperators
namespace Affine.FiniteAlphabet.High
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {p m : ℕ} [Fact p.Prime]

variable {K R : Type*} [Field K] [Fintype K] [Field R] [Fintype R]

lemma odd_commutes (L : K →+ R) (x : Fin 3 → K) :
    L ∘ affineMap (oddMatrix K) 0 x = affineMap (oddMatrix R) 0 (L ∘ x) := by
  rw [odd_action,odd_action]
  funext i
  fin_cases i <;> simp

lemma lift_odd (K : Type*) [Field K] [Fintype K] [CharP K p]
    (hp : p ≠ 2) {α : ℝ}
    (h : degreeMoment α (majority (cut m) ∘ affineMap (oddMatrix (ZMod p)) 0) <
      degreeMoment α (majority (cut m : ZMod p → ℝ))) : Counter K α := by
  have h₂ : (2:K) ≠ 0 := Ring.two_ne_zero ((ringChar.eq K p).trans_ne hp)
  obtain ⟨L,hL⟩ := prime_projection (p:=p) K
  exact transfer L hL (cut m) (by intro x; unfold cut; split <;> simp)
    _ _ (odd_det h₂) (odd_commutes L) h

theorem odd_fifth (K : Type*) [Field K] [Fintype K] [CharP K p] (hp : p ≠ 2) :
    Counter K 5 := by
  have h := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  exact lift_odd K hp (odd_prime_fifth (m:=p/2) (by omega))

theorem char_three (K : Type*) [Field K] [Fintype K] [CharP K 3] :
    Counter K 3 := by
  have he (q : ℕ) [Fact q.Prime] [CharP K q] (h : q = 3) : Counter K 3 :=
    lift_odd K (p:=q) (by omega) (ternary_third h)
  exact he 3 rfl

/-- D97. Dimension three, one common alphabet order, values in {0,1}, no translation. -/
theorem all_fields_fifth (K : Type*) [Field K] [Fintype K] : Counter K 5 := by
  obtain ⟨q,hq⟩ := CharP.exists K
  have hp : Fact q.Prime := ⟨CharP.char_is_prime K q⟩
  by_cases h : q=2
  · subst q
    exact char_two K (by norm_num)
  exact odd_fifth K h

/-- The exact positive threshold for all finite fields of characteristic two. -/
theorem char_two_threshold (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {α : ℝ} (hα : 0 < α) :
    (∀ (n : ℕ) (ord : Fin n → LinearOrder K) (A : Matrix (Fin n) (Fin n) K)
        (b : Fin n → K) (f : (Fin n → K) → ℝ),
      IsUnit A.det → BoolValued f → OrderedCoordinates ord f →
      degreeMoment α f ≤ degreeMoment α (f ∘ affineMap A b)) ↔ α ≤ 1 := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨O,f,A,hb,ho,ha,hl⟩ := char_two K hn
    exact hl.not_ge (h 3 (fun _ => O) A 0 f ha hb ho)
  exact fun h _ ord A b f ha _ ho => local_degree_moment A b ha ord f ho hα h

#print axioms all_fields_fifth
#print axioms char_three
#print axioms char_two_threshold
end
end Affine.FiniteAlphabet.High
