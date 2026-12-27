import Affine.BandSubspace
import Affine.BandHigh
import Affine.BandMass

open Finset Matrix
open scoped BigOperators

namespace Affine.FiniteAlphabet.High
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

def fourierMoment (α : ℝ) (f : (Fin 3 → K) → ℝ) :=
  ∑ ψ, ((charSites ψ).card : ℝ)^α * mass f ψ

theorem character_counter {α : ℝ} (h : Counter K α) :
    ∃ (O : LinearOrder K) (f : (Fin 3 → K) → ℝ) (A : Matrix (Fin 3) (Fin 3) K),
      BoolValued f ∧ OrderedCoordinates (fun _ => O) f ∧ IsUnit A.det ∧
        fourierMoment α (f ∘ affineMap A 0) < fourierMoment α f := by
  obtain ⟨O,f,A,hf,ho,ha,hl⟩ := h
  exact ⟨O,f,A,hf,ho,ha,by simpa only [fourierMoment,← moment_char] using hl⟩

/-- D97 in the additive-character convention. -/
theorem D97 (K : Type*) [Field K] [Fintype K] :
    ∃ (O : LinearOrder K) (f : (Fin 3 → K) → ℝ) (A : Matrix (Fin 3) (Fin 3) K),
      BoolValued f ∧ OrderedCoordinates (fun _ => O) f ∧ IsUnit A.det ∧
        fourierMoment 5 (f ∘ affineMap A 0) < fourierMoment 5 f :=
  character_counter (all_fields_fifth K)

#print axioms D97

end
end Affine.FiniteAlphabet.High

namespace Affine.Band
noncomputable section
open Module
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {k : ℕ}

/-- Uniformly achievable degrees over the given class, with the change chosen per function. -/
def achievable (C : (Cube ι → ℝ) → Prop) : Set ℕ :=
  {d | ∀ f, C f → ∃ (A : Matrix ι ι Bit) (b : Cube ι), A.det ≠ 0 ∧
    ∀ S, walshCoeff (f ∘ affine A b) S ≠ 0 → S.card ≤ d}

lemma optimal {C : (Cube ι → ℝ) → Prop} {d : ℕ}
    (upper : ∀ f, C f → ∃ A : Matrix ι ι Bit, A.det ≠ 0 ∧ DegreeLE (f ∘ affine A 0) d)
    (lower : ∃ f, C f ∧ Obstruction f d) :
    IsLeast (achievable C) d := by
  constructor
  · intro f hf
    obtain ⟨A,hA,hd⟩ := upper f hf
    exact ⟨A,0,hA,(degree_iff _ _).mp hd⟩
  intro d' hd'
  obtain ⟨f,hf,h⟩ := lower
  obtain ⟨A,b,hA,hb⟩ := hd' f hf
  obtain ⟨S,hs,hw⟩ := (obstruction_walsh _ _).mp h A hA b
  exact hw.trans (hb S hs)

theorem D98 (hn : large k 1 < Fintype.card ι) :
    IsLeast (achievable (ends (ι:=ι) k)) (2*k+1) :=
  optimal (fun _ hb => ends_real_upper hb) (ends_real_sharp hn)

theorem D99 (hn : max (4*k) (k*2^k) < Fintype.card ι) :
    IsLeast (achievable (fun f : Cube ι → ℝ => Boolean f ∧ ends k f)) (k+1) := by
  apply optimal
  · intro f hf
    obtain ⟨A,_,ha,hd,_⟩ := ends_boolean_upper hn hf.2 hf.1
    exact ⟨A,ha,hd⟩
  have hk : k < Fintype.card ι := by omega
  obtain ⟨f,hf,hb,h⟩ := ends_boolean_sharp hk
  exact ⟨f,⟨hf,hb⟩,h⟩

theorem D100 {P : Submodule Bit (Cube ι)}
    (hp : Distance P (max (4*k) (budget (finrank Bit P) k))) (hk : k ≤ Fintype.card ι) :
    IsLeast (achievable (fun f : Cube ι → ℝ => Boolean f ∧ Near P k f)) (k+finrank Bit P) := by
  apply optimal
  · intro f hf
    obtain ⟨A,_,ha,hd,_⟩ := subspace_upper hp hf.1 hf.2
    exact ⟨A,ha,hd⟩
  have hs : Distance P k := fun u hu h => lt_of_le_of_lt
    (le_trans (by omega : k ≤ 4*k) (le_max_left _ _)) (hp u hu h)
  obtain ⟨f,hf,hb,h⟩ := subspace_sharp hs hk
  exact ⟨f,⟨hf,hb⟩,h⟩

/-- Includes the zero subspace when the radius exceeds the ambient dimension. -/
theorem D100_all {P : Submodule Bit (Cube ι)}
    (hp : Distance P (max (4*k) (budget (finrank Bit P) k))) :
    IsLeast (achievable (fun f : Cube ι → ℝ => Boolean f ∧ Near P k f))
      (min k (Fintype.card ι)+finrank Bit P) := by
  by_cases hk : k ≤ Fintype.card ι
  · rw [min_eq_left hk]; exact D100 hp hk
  rw [min_eq_right (le_of_not_ge hk)]
  apply optimal
  · intro f _
    exact ⟨1,by simp,fun v _ => le_trans (wt_le _) (by omega)⟩
  have hs : Distance P (Fintype.card ι) := fun u hu h => lt_of_le_of_lt
    (le_trans (by omega : Fintype.card ι ≤ 4*k) (le_max_left _ _)) (hp u hu h)
  obtain ⟨f,hf,hb,h⟩ := subspace_sharp hs le_rfl
  exact ⟨f,⟨hf,fun u _ => ⟨0,P.zero_mem,(wt_le _).trans (le_of_not_ge hk)⟩⟩,h⟩

theorem D101 {B : ι → κ} (hB : Function.Surjective B)
    (hn : large k (Fintype.card κ) < Fintype.card ι) :
    IsLeast (achievable (InBands (blocks B) k)) (2*k+Fintype.card κ) :=
  optimal (fun _ hb => real_upper hb) (real_sharp hB hn)

#print axioms D98
#print axioms D99
#print axioms D100
#print axioms D100_all
#print axioms D101

end
end Affine.Band
