import Affine.BandReal
open Finset Matrix
open scoped BigOperators
namespace Affine.Band
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Module

def code (P : Submodule Bit (Cube ι)) : Cube (Fin (finrank Bit P)) →ₗ[Bit] Cube ι :=
  P.subtype.comp (finBasis Bit P).equivFun.symm.toLinearMap

def Distance (P : Submodule Bit (Cube ι)) (d : ℕ) :=
  ∀ u ∈ P, u ≠ 0 → d < wt u

def Near (P : Submodule Bit (Cube ι)) (k : ℕ) (f : Cube ι → ℝ) :=
  ∀ u, ft f u ≠ 0 → ∃ v ∈ P, wt (u+v) ≤ k

lemma code_sep {P : Submodule Bit (Cube ι)} {d : ℕ} (hp : Distance P d) :
    Separated (code P) d := by
  intro a ha
  have hn : (finBasis Bit P).equivFun.symm a ≠ 0 := fun he =>
    ha ((finBasis Bit P).equivFun.symm.injective (he.trans (map_zero _).symm))
  exact hp _ ((finBasis Bit P).equivFun.symm a).property
    (fun h => hn (Subtype.ext h))

lemma near_iff (P : Submodule Bit (Cube ι)) (k : ℕ) (f : Cube ι → ℝ) :
    Near P k f ↔ InBands (code P) k f := by
  constructor
  · intro h u hu
    obtain ⟨v,hv,h⟩ := h u hu
    refine ⟨(finBasis Bit P).equivFun ⟨v,hv⟩,?_⟩
    simpa [code] using h
  intro h u hu
  obtain ⟨a,ha⟩ := h u hu
  exact ⟨code P a,((finBasis Bit P).equivFun.symm a).property,ha⟩

/-- D100, with no choice of generators in the statement. -/
theorem subspace_upper {P : Submodule Bit (Cube ι)} {k : ℕ}
    (hp : Distance P (max (4*k) (budget (finrank Bit P) k)))
    {f : Cube ι → ℝ} (hf : Boolean f) (hb : Near P k f) :
    ∃ (A : Matrix ι ι Bit) (K : Finset ι), A.det ≠ 0 ∧
      DegreeLE (f ∘ affine A 0) (k + finrank Bit P) ∧
      Uses (f ∘ affine A 0) K ∧ K.card ≤ budget (finrank Bit P) k + finrank Bit P := by
  simpa using boolean_upper (by simpa using code_sep hp) ((near_iff _ _ _).mp hb) hf

theorem subspace_sharp {P : Submodule Bit (Cube ι)} {k : ℕ}
    (hp : Distance P k) (hk : k ≤ Fintype.card ι) :
    ∃ f : Cube ι → ℝ, Boolean f ∧ Near P k f ∧ Obstruction f (k+finrank Bit P) := by
  simpa [near_iff] using boolean_sharp (code_sep hp) hk

lemma ends_walsh (k : ℕ) (f : Cube ι → ℝ) :
    ends k f ↔ ∀ S, walshCoeff f S ≠ 0 → S.card ≤ k ∨ Sᶜ.card ≤ k := by
  constructor
  · intro h S hs
    let u : Cube ι := fun i => if i ∈ S then 1 else 0
    have he : sites u = S := by ext; simp [u]
    have hn : ft f u ≠ 0 := by rw [ft_walsh, he]; exact mul_ne_zero (by simp) hs
    have hh := h u hn
    rw [wt, he] at hh
    rw [card_compl]
    omega
  intro h u hu
  rw [ft_walsh] at hu
  have hh := h _ (right_ne_zero_of_mul hu)
  rw [card_compl] at hh
  unfold wt
  omega

lemma obstruction_walsh (d : ℕ) (f : Cube ι → ℝ) :
    Obstruction f d ↔ ∀ A : Matrix ι ι Bit, A.det ≠ 0 → ∀ b,
      ∃ S, walshCoeff (f ∘ affine A b) S ≠ 0 ∧ d ≤ S.card := by
  constructor
  · intro h A hA b
    obtain ⟨u,hu,hw⟩ := h A hA b
    rw [ft_walsh] at hu
    exact ⟨_,right_ne_zero_of_mul hu,hw⟩
  intro h A hA b
  obtain ⟨S,hs,hw⟩ := h A hA b
  let u : Cube ι := fun i => if i ∈ S then 1 else 0
  have he : sites u = S := by ext; simp [u]
  refine ⟨u,?_,by simpa only [wt,he]⟩
  rw [ft_walsh,he]
  exact mul_ne_zero (by simp) hs

#print axioms subspace_upper
#print axioms subspace_sharp
#print axioms ends_walsh
#print axioms obstruction_walsh

end
end Affine.Band
