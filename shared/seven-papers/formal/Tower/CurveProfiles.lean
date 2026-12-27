import Tower.CurveSteps

namespace Seven.Tower.Curves
open Seven.Tower.Jacobian Seven.Tower.Norm Seven.Tower.Primes Seven.Descent.Global
open Norm.Step Finset
noncomputable section
attribute [local instance] Primes.Data.normNumberField

variable {D : Data} {s : Finset ℕ} {b : Bool} {j : ℕ}

structure FirstLocal (S : Stage D 0 (firstTwist D s b)) : Prop where
  finite : ∀ (i) (h : i ≠ 0) w,
    finitePlace (firstPrime_isPrime h) w ∈ S.H.step.support.finite
  outside : ∀ v, (∀ i, ¬ S.H.step.over v (firstPrime i)) → (S.H.step.places v).Outside
  atRow : ∀ i v, S.H.step.over v (firstPrime i) →
    (firstSeed b i).Applicable (S.H.step.places v) ∨
      (![4,1,1,1,2,2] i = 1 ∧ (S.H.step.places v).Outside)

structure SecondLocal (S : Stage D 1 (packet D s)) : Prop where
  left : ∀ w, finitePlace (show Nat.Prime 19 by decide) w ∈ S.H.step.support.finite
  right : ∀ w, finitePlace (show Nat.Prime 85121 by norm_num) w ∈ S.H.step.support.finite
  core : ∀ q v, S.H.step.over v (if q then 85121 else 19) →
    (secondSeed q).Applicable (S.H.step.places v)
  other : ∀ v, ¬ S.H.step.over v 19 → ¬ S.H.step.over v 85121 → (S.H.step.places v).Outside ∨
    (S.H.step.over v 2 ∧ secondDyadic.Applicable (S.H.step.places v)) ∨
    (S.H.step.over v 11 ∧ secondAt11.Applicable (S.H.step.places v))

structure HigherLocal (S : Stage D (j+2) (packet D s)) : Prop where
  left : ∀ w, finitePlace (D.prP j) w ∈ S.H.step.support.finite
  right : ∀ w, finitePlace (D.prQ j) w ∈ S.H.step.support.finite
  outside : ∀ v, ¬ S.H.step.over v (D.P j) → ¬ S.H.step.over v (D.Q j) → (S.H.step.places v).Outside
  reduction : ∀ k, k = 2*j ∨ k = 2*j+1 →
    (letI : Fact (D.seq k).Prime := ⟨D.prime _ (D.ok k).1⟩
     monicQuintic .J ((integralPacket D s : ℤ) : ZMod (D.seq k))).Separable →
    ∀ v, S.H.step.over v (D.seq k) →
      (S.H.step.places v).Good (D.seq k) (D.residue (j+2) (D.seq k))

structure Places (D : Data) (m : ℕ) : Prop where
  first : ∀ s ⊆ range m, ∀ b : Bool,
    ∃ S : Stage D 0 (firstTwist D s b), FirstLocal S
  second : ∀ s ⊆ range m, ∃ S : Stage D 1 (packet D s), SecondLocal S
  higher : ∀ j < m, ∀ s ⊆ range m, (∀ i ∈ s, j < i) →
    ∃ S : Stage D (j+2) (packet D s), HigherLocal S

theorem over_eq {n : ℕ} {d : ℚ} (S : Stage D n d) (E : Comparison D)
    (avoid : ¬ D.good 85121) (hd : d ≠ 0) (v : S.V) (p : ℕ) :
    (S.link E avoid hd).T.over v p ↔ S.H.step.over v p := by
  have e : (S.link E avoid hd).T.support.label v = S.H.step.support.label v := rfl
  unfold Step.over
  rw [e]
  cases S.H.step.support.label v <;> rfl

theorem places_eq {n : ℕ} {d : ℚ} (S : Stage D n d) (E : Comparison D)
    (avoid : ¬ D.good 85121) (hd : d ≠ 0) (v : S.V) :
    (S.link E avoid hd).T.places v = S.H.step.places v := rfl

theorem Places.quadratic {m : ℕ} (P : Places D m) (E : Comparison D)
    (avoid : ¬ D.good 85121) : Quadratic D m where
  a := by
    intro s hs b
    obtain ⟨S,H⟩ := P.first s hs b
    exact ⟨S.V,S.f,S.link E avoid (first_ne s b), S.realizes E avoid (first_ne s b),
      (S.link E avoid (first_ne s b)).T.first_from_certificates b avoid H.finite
        (by simpa only [over_eq,places_eq] using H.outside)
        (by simpa only [over_eq,places_eq] using H.atRow)⟩
  b := by
    intro s hs
    obtain ⟨S,H⟩ := P.second s hs
    exact ⟨S.V,S.f,S.link E avoid (packet_ne D s), S.realizes E avoid (packet_ne D s),
      (S.link E avoid (packet_ne D s)).T.second_from_certificates H.left H.right
        (by simpa only [over_eq,places_eq] using H.core)
        (by simpa only [over_eq,places_eq] using H.other)⟩
  pair := by
    intro j hj s hs ha
    obtain ⟨S,H⟩ := P.higher j hj s hs ha
    exact ⟨S.V,S.f,S.link E avoid (packet_ne D s), S.realizes E avoid (packet_ne D s),
      (S.link E avoid (packet_ne D s)).T.higher_of_places j avoid H.left H.right
        (by simpa only [over_eq,places_eq] using H.outside)
        (by simpa only [over_eq,places_eq,Primes.Data.P,Primes.Data.Q] using H.reduction _ (.inl rfl) (fresh_separable D (.inl rfl) ha))
        (by simpa only [over_eq,places_eq,Primes.Data.P,Primes.Data.Q] using H.reduction _ (.inr rfl) (fresh_separable D (.inr rfl) ha))⟩

end
#print axioms Places.quadratic
end Seven.Tower.Curves
