import Width.BlockCode
import Width.Projection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

open scoped Matrix BigOperators

namespace Width

/-- Exact-overlap alphabet representation used by the Lovász bound.
    Orthogonality here is on nonconfusable letters. -/
structure AlphabetRepresentation {A H : Type*} [Fintype H]
    (r : A → A → Prop) (τ : ℝ) where
  vector : A → H → ℝ
  handle : H → ℝ
  unit : ∀ a, vector a ⬝ᵥ vector a = 1
  handle_unit : handle ⬝ᵥ handle = 1
  orthogonal : ∀ a b, ¬ r a b → vector a ⬝ᵥ vector b = 0
  overlap : ∀ a, (handle ⬝ᵥ vector a)^2 = τ⁻¹

theorem block_le_theta {A S H : Type*} [Fintype A] [Fintype S] [Fintype H]
    {r : A → A → Prop} {E : Edges A S} {n i m : ℕ} {s t u v : S} {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hτ : 0 < τ)
    (C : Code r E n s t) (hr : ∀ a, r a a)
    (hu : Reachable E s i u) (hv : Productive E n t (i+m) v) :
    (block E i m v u : ℝ) ≤ τ^m := by
  classical
  let U : Segment E i m u v → (Fin m → H) → ℝ :=
    fun p d => ∏ j, Rep.vector (p.val j).1 (d j)
  let h : (Fin m → H) → ℝ := fun d => ∏ j, Rep.handle (d j)
  have hh : h ⬝ᵥ h = 1 := by
    simp only [h, dot_tensor_word, Rep.handle_unit, Finset.prod_const_one]
  have hunit : ∀ p, U p ⬝ᵥ U p = 1 := by
    intro p
    simp only [U, dot_tensor_word, Rep.unit, Finset.prod_const_one]
  have horth : ∀ p q, p ≠ q → U p ⬝ᵥ U q = 0 := by
    intro p q hpq
    obtain ⟨j,hj⟩ := segment_separated C hr hu hv hpq
    simp only [U, dot_tensor_word]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Rep.orthogonal _ _ hj)
  have hoverlap : ∀ p, (h ⬝ᵥ U p)^2 = (τ^m)⁻¹ := by
    intro p
    simp only [h, U, dot_tensor_word, ← Finset.prod_pow, Rep.overlap, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, inv_pow]
  have hb := bessel h U hunit horth
  simp only [hh, hoverlap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
  rw [block]
  exact (div_le_iff₀ (pow_pos hτ m)).mp (by simpa [div_eq_mul_inv] using hb) |>.trans_eq (one_mul _)

/-- Formulation of the larger-conjugate hypothesis using the integer
    polynomials that vanish at the original real number. -/
def ConjugateAbove (τ : ℝ) : Prop :=
  ∃ z : ℂ, τ < ‖z‖ ∧ ∀ p : Polynomial ℤ,
    p.eval₂ (Int.castRingHom ℝ) τ = 0 → p.eval₂ (Int.castRingHom ℂ) z = 0

theorem conjugateAbove_pow_ne_nat {τ : ℝ} (hτ : 0 < τ) (h : ConjugateAbove τ)
    {m : ℕ} (hm : 0 < m) (N : ℕ) : (N : ℝ) ≠ τ^m := by
  intro heq
  obtain ⟨z, hz, hpoly⟩ := h
  let p : Polynomial ℤ := Polynomial.X^m - Polynomial.C (N : ℤ)
  have hr : p.eval₂ (Int.castRingHom ℝ) τ = 0 := by
    simp [p, Polynomial.eval₂_X_pow, ← heq]
  have hc := hpoly p hr
  have heq' : z^m = (N : ℂ) := by
    simpa [p, Polynomial.eval₂_X_pow, sub_eq_zero] using hc
  have hn := congrArg norm heq'
  simp only [norm_pow, Complex.norm_natCast] at hn
  have hlt : τ^m < ‖z‖^m := pow_lt_pow_left₀ hz hτ.le hm.ne'
  linarith

end Width


