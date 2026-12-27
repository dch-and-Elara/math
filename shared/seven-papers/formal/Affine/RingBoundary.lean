import Affine.ProductBoundary

open scoped BigOperators
open Finset Matrix

namespace Affine.FiniteAlphabet

variable {I R S : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype S]

/-- Average over all subsets of a fixed cardinality, for every convex test. -/
def RevealLe (g f : (I → R) → ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ), ConvexOn ℝ Set.univ φ → ∀ k : ℕ,
    (𝔼 J : Reveal I k, revealEval J.val g φ) ≤ 𝔼 J : Reveal I k, revealEval J.val f φ

theorem revealEval_alphabet_equiv [Nonempty R] [Nonempty S] (e : R ≃ S) (J : Finset I)
    (f : (I → S) → ℝ) (φ : ℝ → ℝ) :
    revealEval J (fun x => f (e ∘ x)) φ = revealEval J f φ := by
  unfold revealEval
  simp only [posterior_alphabet_equiv]
  exact Fintype.expect_equiv (Equiv.piCongrRight (fun _ : I => e)) _ _ (fun _ => rfl)

theorem revealLe_alphabet_equiv [Nonempty R] [Nonempty S] (e : R ≃ S)
    (g f : (I → S) → ℝ) :
    RevealLe (fun x => g (e ∘ x)) (fun x => f (e ∘ x)) ↔ RevealLe g f := by
  simp only [RevealLe, revealEval_alphabet_equiv]

theorem local_revealLe [CommRing R] [IsLocalRing R] [LinearOrder I]
    (L : Matrix I I R) (b : I → R) (hL : IsUnit L.det)
    (ord : I → LinearOrder R) (f : (I → R) → ℝ) (hf : OrderedCoordinates ord f) :
    RevealLe (f ∘ affineMap L b) f := by
  have he : (f ∘ affineMap L b) ∘ affineMap L⁻¹ (-(L⁻¹ *ᵥ b)) = f := by
    funext x
    simp [affineMap_cancel L b hL]
  intro φ hφ k
  have h := local_averaged_reveal L⁻¹ (-(L⁻¹ *ᵥ b)) (invertible_inverse_unit L hL)
    ord (f ∘ affineMap L b) (by rwa [he]) φ hφ k
  rwa [he] at h

theorem reveal_singleton_two (f : (Fin 2 → R) → ℝ) :
    (𝔼 J : Reveal (Fin 2) 1, revealEval J.val f (fun t => t^2)) =
      (energy {0} f + energy {1} f) / 2 := by
  rw [← Fintype.expect_equiv singletonReveal (fun i => energy {i} f)
    (fun J => revealEval J.val f (fun t => t^2)) (fun _ => rfl)]
  simp [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

/-- The very same two-coordinate swap violates the singleton convex test. -/
theorem reveal_two_strict [Nonempty R] (T : Equiv.Perm (Fin 2 → R)) (f : (Fin 2 → R) → ℝ)
    (hn : resamplingNoise (1/2) f < resamplingNoise (1/2) (f ∘ T)) :
    (𝔼 J : Reveal (Fin 2) 1, revealEval J.val f (fun t => t^2)) <
      𝔼 J : Reveal (Fin 2) 1, revealEval J.val (f ∘ T) (fun t => t^2) := by
  have h := noise_two_difference f (f ∘ T)
    (Fintype.expect_equiv T _ _ (fun _ => rfl)).symm
    (Fintype.expect_equiv T _ _ (fun _ => rfl)).symm (1/2)
  rw [reveal_singleton_two, reveal_singleton_two]
  linarith only [h,hn]

def RingComparison (R : Type*) [CommRing R] [Fintype R] : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [LinearOrder I] (L : Matrix I I R)
    (b : I → R), IsUnit L.det → ∀ (ord : I → LinearOrder R) (f : (I → R) → ℝ),
    OrderedCoordinates ord f →
    let g := f ∘ affineMap L b
    RevealLe g f ∧
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → resamplingNoise ρ g ≤ resamplingNoise ρ f) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 → degreeMoment α f ≤ degreeMoment α g)

theorem ring_comparison_iff [CommRing R] [Nontrivial R] :
    RingComparison R ↔ IsLocalRing R := by
  constructor
  · intro h
    by_contra hnl
    obtain ⟨ord,L,f,hL,_,hf,_,_,hn,_⟩ := nonlocal_arbitrary_order_counterexample hnl
    have hs := reveal_two_strict (affineBijection L 0 hL) f (hn _ (by norm_num) (by norm_num))
    exact hs.not_ge ((h (Fin 2) L 0 hL ord f hf).1 _ square_convex 1)
  · intro h I _ _ _ L b hL ord f hf
    exact ⟨local_revealLe L b hL ord f hf,local_resampling_noise L b hL ord f hf,
      fun _ ha ha' => local_degree_moment L b hL ord f hf ha ha'⟩

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.reveal_two_strict
#print axioms Affine.FiniteAlphabet.ring_comparison_iff
