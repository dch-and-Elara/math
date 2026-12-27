import Tower.NormSteps

namespace Seven.Tower.Norm
open Primes Finset
noncomputable section

namespace Local
variable (L : Local) (P Q U : Type) [AddCommGroup P] [AddCommGroup Q] [AddCommGroup U]

/-- The same point groups occur at the output of a step and at the
inputs of the next one. The local groups in the product are separate. -/
def Realizes : Prop :=
  Nonempty (L.A ≃+ P) ∧ Nonempty (L.B ≃+ Q) ∧ Nonempty (L.U ≃+ U)

variable {L P Q U}
theorem Realizes.lower (h : L.Realizes P Q U) [Finite P] [Finite Q] :
    Finite L.A ∧ Finite L.B := by
  obtain ⟨⟨e⟩,⟨f⟩,_⟩ := h
  exact ⟨Finite.of_equiv P e.symm.toEquiv,Finite.of_equiv Q f.symm.toEquiv⟩

theorem Realizes.upper {D : Data} {n : ℕ} {V : Type} [Fintype V]
    {A B T : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]
    {S : Step D n V A B T} (h : S.pts.Realizes P Q U) [Finite P] [Finite Q]
    (avoid : ¬ D.good 85121) : Finite U := by
  obtain ⟨a,b⟩ := h.lower
  have := S.points_finite avoid
  obtain ⟨e⟩ := h.2.2
  exact Finite.of_equiv S.pts.U e.toEquiv
end Local

variable (D : Data) (X Y : ℕ → ℚ → Type)
  [∀ n d, AddCommGroup (X n d)] [∀ n d, AddCommGroup (Y n d)]

/-- Y is the family of global point groups. Only finite generation
at rational twists is required, and their ranks are the ranks in descent. -/
structure Family (m : ℕ) : Prop where
  rational : ∀ s ⊆ range m, ∀ a b,
    Module.Finite ℤ (Y 0 (baseTwist D s a b)) ∧
    Descent (X 0 (baseTwist D s a b)) s a b (Module.finrank ℤ (Y 0 (baseTwist D s a b)))
  a : ∀ s ⊆ range m, ∀ b,
    ∃ (V : Type) (_ : Fintype V)
      (S : Step D 0 V (X 0 (baseTwist D s false b)) (X 0 (baseTwist D s true b))
        (X 1 (firstTwist D s b))),
      S.pts.Realizes (Y 0 (baseTwist D s false b)) (Y 0 (baseTwist D s true b))
        (Y 1 (firstTwist D s b)) ∧ S.SelmerFormula ∧ S.First b
  b : ∀ s ⊆ range m,
    ∃ (V : Type) (_ : Fintype V)
      (S : Step D 1 V (X 1 (firstTwist D s false)) (X 1 (firstTwist D s true))
        (X 2 (packet D s))),
      S.pts.Realizes (Y 1 (firstTwist D s false)) (Y 1 (firstTwist D s true))
        (Y 2 (packet D s)) ∧ S.SelmerFormula ∧ S.Second
  pair : ∀ j < m, ∀ s ⊆ range m, (∀ i ∈ s, j < i) →
    ∃ (V : Type) (_ : Fintype V)
      (S : Step D (j+2) V (X (j+2) (packet D s))
        (X (j+2) (packet D s * D.radicand (j+2))) (X (j+3) (packet D s))),
      S.pts.Realizes (Y (j+2) (packet D s))
        (Y (j+2) (packet D s * D.radicand (j+2))) (Y (j+3) (packet D s)) ∧
      S.SelmerFormula ∧ S.Higher j

namespace Family
variable {D X Y} {m : ℕ} (H : Family D X Y m)
include H

theorem rational_finite (s : Finset ℕ) (hs : s ⊆ range m) (a b : Bool) :
    Finite (Y 0 (baseTwist D s a b)) := by
  obtain ⟨_,h⟩ := H.rational s hs a b
  exact h.finite _

theorem first_finite (avoid : ¬ D.good 85121) (s : Finset ℕ) (hs : s ⊆ range m) (b : Bool) :
    Finite (Y 1 (firstTwist D s b)) := by
  obtain ⟨V,_,S,hr,_⟩ := H.a s hs b
  have := H.rational_finite s hs false b
  have := H.rational_finite s hs true b
  exact hr.upper (S := S) avoid

theorem layer_finite (avoid : ¬ D.good 85121) (j : ℕ) (hj : j ≤ m) (s : Finset ℕ) (hs : s ⊆ range m)
    (ha : ∀ i ∈ s, j ≤ i) : Finite (Y (j+2) (packet D s)) := by
  induction j generalizing s with
  | zero =>
    obtain ⟨V,_,S,hr,_⟩ := H.b s hs
    have := H.first_finite avoid s hs false
    have := H.first_finite avoid s hs true
    exact hr.upper (S := S) avoid
  | succ j ih =>
    obtain ⟨V,_,S,hr,_⟩ := H.pair j hj s hs ha
    have := ih (by omega) s hs (fun i hi => Nat.le_of_succ_le (ha i hi))
    have : Finite (Y (j+2) (packet D s * D.radicand (j+2))) := by
      rw [twist_next D ha]
      apply ih (by omega) _ (insert_subset (mem_range.mpr hj) hs)
      intro i h
      rcases mem_insert.mp h with rfl|h
      · exact le_rfl
      exact Nat.le_of_succ_le (ha i h)
    exact hr.upper (S := S) avoid

theorem inputs (avoid : ¬ D.good 85121)
    (signs : ∀ k, 2 ≤ k → k < 2*m → Signs (D.seq k)) : Inputs D X m where
  signs := signs
  rational s hs a b := ⟨_,(H.rational s hs a b).2⟩
  a := by
    intro s hs b
    obtain ⟨V,_,S,hr,h⟩ := H.a s hs b
    have := H.rational_finite s hs false b
    have := H.rational_finite s hs true b
    exact ⟨V,_,S,hr.lower.1,hr.lower.2,h⟩
  b := by
    intro s hs
    obtain ⟨V,_,S,hr,h⟩ := H.b s hs
    have := H.first_finite avoid s hs false
    have := H.first_finite avoid s hs true
    exact ⟨V,_,S,hr.lower.1,hr.lower.2,h⟩
  pair := by
    intro j hj s hs ha
    obtain ⟨V,_,S,hr,h⟩ := H.pair j hj s hs ha
    have := H.layer_finite avoid j hj.le s hs (fun i hi => (ha i hi).le)
    have : Finite (Y (j+2) (packet D s * D.radicand (j+2))) := by
      rw [twist_next D ha]
      apply H.layer_finite avoid j hj.le _ (insert_subset (mem_range.mpr hj) hs)
      intro i h
      rcases mem_insert.mp h with rfl|h
      · exact le_rfl
      exact (ha i h).le
    exact ⟨V,_,S,hr.lower.1,hr.lower.2,h⟩

end Family
end
#print axioms Family.layer_finite
#print axioms Family.inputs
end Seven.Tower.Norm
