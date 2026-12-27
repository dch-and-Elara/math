import Ising.Sequence
import Pins.Holley

namespace Ising
open Filter
open scoped Topology

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]

theorem full_sequence_iff (J : ∀ n, Interaction (V n))
    (hh : ∀ n, FiniteHolley (V n)) (hd : ∀ n, DSS (J n)) (hl : ∀ n, Lebowitz (J n)) :
    Tendsto (fun n ↦ matrixNorm (correlationMatrix (J n))) atTop atTop ↔
    ∃ (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (h1 : ∀ n, p n ≤ 1)
      (f : ∀ n, ZeroState (V n) → ℝ),
      Tendsto p atTop (𝓝 0) ∧ (∀ n s, f n s = 1 ∨ f n s = -1) ∧
      (∀ᶠ n in atTop, 87/256 ≤ variance (zeroLaw (J n)) (f n)) ∧
      Tendsto (fun n ↦ jointClue (zeroLaw (J n))
        (bernoulliMask (p n) (hp n) (h1 n)) (f n)) atTop (𝓝 1) := by
  have hc := fun n => boundary_of_holley (hh n) (J n)
  refine ⟨divergence_gives_boolean_sequence J hc hl, ?_⟩
  rintro ⟨p,hp,h1,f,hp0,_,_,hlim⟩
  exact clue_sequence_forces_divergence J hd hc (fun _ => ∅) (fun _ _ => false) (fun _ => 0)
    (fun n => bernoulliMask (p n) (hp n) (h1 n)) f p hp
    (fun n i => (bernoulli_reveal (p n) (hp n) (h1 n) i).le) hp0
    (by norm_num : (0:ℝ) < 1/2)
    (hlim.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))

#print axioms full_sequence_iff
end Ising
