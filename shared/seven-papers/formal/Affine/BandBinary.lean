import Affine.BandLift
import Affine.Moments
open Finset Matrix
open scoped BigOperators
namespace Affine.FiniteAlphabet.High
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {p m : ℕ} [Fact p.Prime]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The binary Walsh moment is exactly the subset-difference moment. -/
lemma binary_moment (α : ℝ) (f : Cube I → ℝ) : degreeMoment α f = moment α f := by
  have he : (fun S => walshCoeff f S ^ 2) = supportMass f := by
    apply unique_supportMass
    intro J
    change Affine.revealEval J f (fun t => t^2) = _
    rw [reveal_parseval, ← sum_filter]
    congr 1
    ext S
    simp
  rw [degreeMoment,← he]
  rfl

theorem binary_threshold {α : ℝ} (h : 0 < α) :
    (∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) Bit) (b : Cube (Fin n)) (f : Cube (Fin n) → ℝ),
      L.det ≠ 0 → IsIncreasing f →
      degreeMoment α f ≤ degreeMoment α (f ∘ affineMap L b)) ↔ α ≤ 1 := by
  simp only [binary_moment]
  exact binary_moment_threshold h

lemma convert_sign (α : ℝ) (h : 1 < α) (f : Cube I → ℝ) :
    moment α (fun x => (f x+1)/2) = moment α f / 4 := by
  rw [moment,moment,sum_div]
  apply sum_congr rfl
  intro S _
  by_cases hs : S = ∅
  · simp [hs, Real.zero_rpow (show α ≠ 0 by linarith)]
  have hw : (𝔼 x, walsh S x) = 0 := by
    simpa [walshCoeff,walsh,Ne.symm hs] using walsh_orthogonal (∅ : Finset I) S
  have he : walshCoeff (fun x => (f x+1)/2) S = walshCoeff f S / 2 := by
    have hh (x : Cube I) : (f x+1)/2 * walsh S x =
        (f x * walsh S x + walsh S x)*(1/2) := by ring
    simp only [walshCoeff,hh,← expect_mul,expect_add_distrib,hw]
    ring
  rw [he]; ring

def bit (x : Bit) : ℝ := (sign x + 1) / 2

lemma bit_values : BoolValued bit := by
  intro x
  rcases bit_cases x with rfl|rfl <;> norm_num [bit]

lemma bit_vote (x : Cube (Fin 3)) : majority bit x = (majority3 x+1)/2 := by
  unfold majority bit vote majority3
  ring

lemma binary_loss {α : ℝ} (h : 1 < α) :
    degreeMoment α (majority bit ∘ affineMap majorityMatrix 0) < degreeMoment α (majority bit) := by
  have hf : majority bit = fun x => (majority3 x+1)/2 := funext bit_vote
  have hg : majority bit ∘ affineMap majorityMatrix 0 =
      fun x => ((majority3 ∘ affine majorityMatrix 0) x+1)/2 := funext fun _ => bit_vote _
  rw [binary_moment,binary_moment,hg,hf,convert_sign _ h,convert_sign _ h]
  exact div_lt_div_of_pos_right (three_bit_high_moment_counterexample h).2.2.2 (by norm_num)

variable {K : Type*} [Field K] [Fintype K]

def evenMatrix (K : Type*) [Field K] : Matrix (Fin 3) (Fin 3) K :=
  !![1,1,0;1,0,1;0,1,0]

lemma even_action (x : Fin 3 → K) :
    affineMap (evenMatrix K) 0 x = tripleVec (x 0+x 1) (x 0+x 2) (x 1) := by
  funext i
  fin_cases i <;> simp [affineMap,evenMatrix,dotProduct,Fin.sum_univ_three]

theorem char_two (K : Type*) [Field K] [Fintype K] [CharP K 2] {α : ℝ} (h : 1 < α) :
    Counter K α := by
  obtain ⟨L,hL⟩ := prime_projection (p:=2) K
  apply transfer L hL bit bit_values (evenMatrix K) majorityMatrix _ _ (binary_loss h)
  · simp [Matrix.det_fin_three,evenMatrix]
  intro x
  change L ∘ affineMap (evenMatrix K) 0 x = affineMap (evenMatrix Bit) 0 _
  rw [even_action,even_action]
  funext i
  fin_cases i <;> simp

#print axioms binary_threshold
#print axioms char_two
end
end Affine.FiniteAlphabet.High
