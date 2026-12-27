import Tower.NormProfile
import Tower.NormRational

namespace Seven.Tower.Norm
open Primes Finset
noncomputable section

variable (D : Data)

/-- Raw twisting parameter of the members of the chosen subset. -/
def packet (s : Finset ℕ) : ℚ := ∏ i ∈ s, D.radicand (i+2)
def firstTwist (s : Finset ℕ) (b : Bool) : ℚ :=
  if b then packet D s * D.radicand 1 else packet D s
def baseTwist (s : Finset ℕ) (a b : Bool) : ℚ :=
  if a then firstTwist D s b * D.radicand 0 else firstTwist D s b

theorem twist_eq (s : Finset ℕ) (a b : Bool) :
    baseTwist D s a b = ((oldJ a b).twist : ℚ) * ∏ i ∈ s, ((D.P i : ℚ) * D.Q i) := by
  cases a <;> cases b <;>
    norm_num [baseTwist,firstTwist,packet,Data.radicand,oldJ,
      Seven.Descent.Archive.J0,Seven.Descent.Archive.J1,
      Seven.Descent.Archive.J2,Seven.Descent.Archive.J3] <;> ring

theorem twist_next {s : Finset ℕ} {j : ℕ} (ha : ∀ i ∈ s, j < i) :
    packet D s * D.radicand (j+2) = packet D (insert j s) := by
  rw [packet,packet,prod_insert (show j ∉ s from fun h => (ha j h).false),mul_comm]

variable (X : ℕ → ℚ → Type) [∀ n d, AddCommGroup (X n d)]

/-- X n d is the two-primary group at the n-th field with twist d.
No order or residue degrees occur among the inputs. -/
structure Inputs (m : ℕ) : Prop where
  signs : ∀ k, 2 ≤ k → k < 2*m → Signs (D.seq k)
  rational : ∀ s ⊆ range m, ∀ a b, RationalData (X 0 (baseTwist D s a b)) s a b
  a : ∀ s ⊆ range m, ∀ b,
    ∃ (V : Type) (_ : Fintype V)
      (S : Step D 0 V (X 0 (baseTwist D s false b)) (X 0 (baseTwist D s true b))
        (X 1 (firstTwist D s b))),
      Finite S.pts.A ∧ Finite S.pts.B ∧ S.SelmerFormula ∧ S.First b
  b : ∀ s ⊆ range m,
    ∃ (V : Type) (_ : Fintype V)
      (S : Step D 1 V (X 1 (firstTwist D s false)) (X 1 (firstTwist D s true))
        (X 2 (packet D s))),
      Finite S.pts.A ∧ Finite S.pts.B ∧ S.SelmerFormula ∧ S.Second
  pair : ∀ j < m, ∀ s ⊆ range m, (∀ i ∈ s, j < i) →
    ∃ (V : Type) (_ : Fintype V)
      (S : Step D (j+2) V (X (j+2) (packet D s))
        (X (j+2) (packet D s * D.radicand (j+2))) (X (j+3) (packet D s))),
      Finite S.pts.A ∧ Finite S.pts.B ∧ S.SelmerFormula ∧ S.Higher j

namespace Inputs
variable {D X} {m : ℕ} (H : Inputs D X m)
include H

theorem rational_finite (s : Finset ℕ) (hs : s ⊆ range m) (a b : Bool) :
    Finite (X 0 (baseTwist D s a b)) :=
  Nat.finite_of_card_ne_zero ((H.rational s hs a b).card.trans_ne (by positivity))

theorem first_finite (s : Finset ℕ) (hs : s ⊆ range m) (b : Bool) :
    Finite (X 1 (firstTwist D s b)) := by
  obtain ⟨V,_,S,_⟩ := H.a s hs b
  have := H.rational_finite s hs false b
  have := H.rational_finite s hs true b
  exact S.finite

theorem layer_finite (j : ℕ) (hj : j ≤ m) (s : Finset ℕ) (hs : s ⊆ range m)
    (ha : ∀ i ∈ s, j ≤ i) : Finite (X (j+2) (packet D s)) := by
  induction j generalizing s with
  | zero =>
    obtain ⟨V,_,S,_⟩ := H.b s hs
    have := H.first_finite s hs false
    have := H.first_finite s hs true
    exact S.finite
  | succ j ih =>
    obtain ⟨V,_,S,_⟩ := H.pair j hj s hs ha
    have := ih (by omega) s hs (fun i hi => Nat.le_of_succ_le (ha i hi))
    have : Finite (X (j+2) (packet D s * D.radicand (j+2))) := by
      rw [twist_next D ha]
      apply ih (by omega) _ (insert_subset (mem_range.mpr hj) hs)
      intro i h
      rcases mem_insert.mp h with rfl|h
      · exact le_rfl
      exact Nat.le_of_succ_le (ha i h)
    exact S.finite

/-- Extraction of the original, unmodified Tower.Quadratic interface. -/
def steps (H : Inputs D X m) (avoid : ¬ D.good 85121) : Order.NormSteps m where
  first s b := Nat.card (X 1 (firstTwist D s b))
  layer j s := Nat.card (X (j+2) (packet D s))
  f j := D.residue (j+2) (D.P j)
  g j := D.residue (j+2) (D.Q j)
  df j _ := D.residue_one_two _ _ (D.prP j)
  dg j _ := D.residue_one_two _ _ (D.prQ j)
  stepA := by
    intro s hs b
    obtain ⟨V,_,S,_,_,hf,ha⟩ := H.a s hs b
    have := H.rational_finite s hs false b
    have := H.rational_finite s hs true b
    rw [S.order avoid hf 4 (by decide) (S.indices_a b ha),
      (H.rational s hs false b).card,(H.rational s hs true b).card]
  stepB := by
    intro s hs
    obtain ⟨V,_,S,_,_,hf,hb⟩ := H.b s hs
    have := H.first_finite s hs false
    have := H.first_finite s hs true
    exact S.order avoid hf 4 (by decide) (S.indices_b avoid hb)
  higher := by
    intro j hj s hs ha
    obtain ⟨V,_,S,_,_,hf,hp⟩ := H.pair j hj s hs ha
    have := H.layer_finite j hj.le s hs (fun i hi => (ha i hi).le)
    have : Finite (X (j+2) (packet D s * D.radicand (j+2))) := by
      rw [twist_next D ha]
      apply H.layer_finite j hj.le _ (insert_subset (mem_range.mpr hj) hs)
      intro i h
      rcases mem_insert.mp h with rfl|h
      · exact le_rfl
      exact (ha i h).le
    have hd : 2 ≤ Step.contribution D j := by
      rw [Step.contribution_eq,pow_succ]
      have h : 0 < 2^(j+2) := by positivity
      omega
    rw [← twist_next D ha]
    have signs : Signs (D.P j) ∧ Signs (D.Q j) := by
      by_cases hj' : j = 0
      · subst j; simpa [Data.P,Data.Q] using seed_signs
      exact ⟨H.signs _ (by omega) (by omega),H.signs _ (by omega) (by omega)⟩
    exact S.order avoid hf _ hd (S.indices_higher j avoid signs hp)

theorem final_card (avoid : ¬ D.good 85121) :
    Nat.card (X (m+2) 1) = 2^((8*(m+2)-6)*2^m+8) := by
  have h := (H.steps avoid).final_order
  change Nat.card (X (m+2) (packet D ∅)) = _ at h
  simpa [packet] using h

theorem top_bridge (avoid : ¬ D.good 85121) [Fintype (X (m+2) 1)] :
    Fintype.card (X (m+2) 1) = (H.steps avoid).layer m ∅ := by
  rw [← Nat.card_eq_fintype_card,H.final_card avoid,(H.steps avoid).final_order]

end Inputs
end
#print axioms Inputs.layer_finite
#print axioms Inputs.steps
#print axioms Inputs.final_card
#print axioms Inputs.top_bridge
end Seven.Tower.Norm
