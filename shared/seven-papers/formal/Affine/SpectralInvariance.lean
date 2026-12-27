import Affine.GroupedMoment

open Finset

namespace Affine.FiniteAlphabet

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]

def symbols (p : I → Equiv.Perm A) : Equiv.Perm (I → A) := Equiv.piCongrRight p

def permuteCoordinates (e : Equiv.Perm I) : Equiv.Perm (I → A) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp [Function.comp_def]
  right_inv x := by funext i; simp [Function.comp_def]

def CoordinateSymbolEquivalent (f g : (I → A) → ℝ) :=
  ∃ (e : Equiv.Perm I) (p : I → Equiv.Perm A), g = f ∘ symbols p ∘ permuteCoordinates e

theorem energy_symbols (J : Finset I) (f : (I → A) → ℝ) (p : I → Equiv.Perm A) :
    energy J (f ∘ symbols p) = energy J f := by
  have he (x : I → A) : posterior J (f ∘ symbols p) x = posterior J f (symbols p x) := by
    simp only [posterior_splice]
    apply Fintype.expect_equiv (symbols p)
    intro y
    change f (symbols p (splice J x y)) = f (splice J (symbols p x) (symbols p y))
    congr 1
    funext i
    by_cases h : i ∈ J <;> simp [splice,h,symbols]
  unfold energy revealEval
  simp only [he]
  exact Fintype.expect_equiv (symbols p) _ _ (fun _ => rfl)

theorem energy_permuteCoordinates (J : Finset I) (f : (I → A) → ℝ) (e : Equiv.Perm I) :
    energy J (f ∘ permuteCoordinates e) = energy (J.map e.symm.toEmbedding) f := by
  have he (x : I → A) : posterior J (f ∘ permuteCoordinates e) x =
      posterior (J.map e.symm.toEmbedding) f (permuteCoordinates e x) := by
    simp only [posterior_splice]
    apply Fintype.expect_equiv (permuteCoordinates e)
    intro y
    change f (permuteCoordinates e (splice J x y)) =
      f (splice (J.map e.symm.toEmbedding) (permuteCoordinates e x) (permuteCoordinates e y))
    congr 1
    funext i
    by_cases h : e i ∈ J <;> simp [splice,permuteCoordinates,h]
  unfold energy revealEval
  simp only [he]
  exact Fintype.expect_equiv (permuteCoordinates e) _ _ (fun _ => rfl)

theorem noise_symbol_equivalent {f g : (I → A) → ℝ} (h : CoordinateSymbolEquivalent f g) (ρ : ℝ) :
    resamplingNoise ρ g = resamplingNoise ρ f := by
  obtain ⟨e,p,rfl⟩ := h
  simp only [← Function.comp_assoc f (symbols p) (permuteCoordinates e), resamplingNoise,
    energy_permuteCoordinates, energy_symbols]
  let E := e.symm.finsetCongr
  apply Eq.trans _ (Equiv.sum_comp E (fun J : Finset I => Affine.maskProb ρ J * energy J f))
  apply sum_congr rfl
  intro J _
  change Affine.maskProb ρ J * energy (E J) f = Affine.maskProb ρ (E J) * energy (E J) f
  simp [Affine.maskProb,card_compl,E]

theorem firstLevel_symbol_equivalent {f g : (I → A) → ℝ} (h : CoordinateSymbolEquivalent f g) :
    firstLevel g = firstLevel f := by
  obtain ⟨e,p,rfl⟩ := h
  have htwo (i : I) (F : (I → A) → ℝ) : supportMass F {i} = energy {i} F - energy ∅ F := by
    have h₀ : Iic (∅ : Finset I) = {∅} := by ext S; simp
    have h₁ : Iic ({i} : Finset I) = {∅, {i}} := by
      ext S
      simp only [mem_Iic, mem_insert, mem_singleton]
      exact subset_singleton_iff
    have h₂ := sum_supportMass (∅ : Finset I) F
    rw [h₀, sum_singleton] at h₂
    have h₃ := sum_supportMass ({i} : Finset I) F
    rw [h₁, sum_insert (by simp), sum_singleton, h₂] at h₃
    linarith
  unfold firstLevel
  rw [← Equiv.sum_comp e.symm (fun i => supportMass f {i})]
  apply sum_congr rfl
  intro i _
  simp only [htwo, ← Function.comp_assoc f (symbols p) (permuteCoordinates e),
    energy_permuteCoordinates,energy_symbols, map_singleton, map_empty, Equiv.coe_toEmbedding]

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.noise_symbol_equivalent
#print axioms Affine.FiniteAlphabet.firstLevel_symbol_equivalent
