import Quantum.Congruence
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Ring.GeomSum

open scoped BigOperators ComplexConjugate Matrix
open Matrix
set_option linter.unusedSectionVars false

namespace Quantum

variable {d : ℕ} [NeZero d]

noncomputable def root (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

theorem root_primitive : IsPrimitiveRoot (root d) d :=
  Complex.isPrimitiveRoot_exp _ (NeZero.ne d)

theorem conj_root_mul : conj (root d) * root d = 1 := by
  unfold root
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h : conj (2 * (Real.pi : ℂ) * Complex.I / d) +
      2 * (Real.pi : ℂ) * Complex.I / d = 0 := by
    have h2 : conj (2 : ℂ) = 2 := map_ofNat _ _
    simp [map_div₀, map_mul, h2, neg_div]
  rw [h, Complex.exp_zero]

noncomputable def phase (m j : Fin d) : ℂ := root d ^ (m.val * j.val)

theorem phase_norm (m j : Fin d) : conj (phase m j) * phase m j = 1 := by
  simp [phase, ← mul_pow, conj_root_mul]

theorem phase_ne_zero (m j : Fin d) : phase m j ≠ 0 := by
  have h := phase_norm m j
  exact fun hz => by simp [hz] at h

theorem phase_sum (m l : Fin d) (h : m ≠ l) :
    (∑ j : Fin d, phase m j * conj (phase l j)) = 0 := by
  let z := root d ^ m.val * conj (root d ^ l.val)
  have hnorm : conj (root d ^ l.val) * root d ^ l.val = 1 := by
    simp [← mul_pow, conj_root_mul]
  have hz : z ≠ 1 := by
    intro he
    have hp : root d ^ m.val = root d ^ l.val := by
      calc
        _ = z * root d ^ l.val := by rw [show z = _ from rfl, mul_assoc, hnorm, mul_one]
        _ = _ := by rw [he, one_mul]
    exact h (Fin.ext (root_primitive.pow_inj m.isLt l.isLt hp))
  have hpZ : z ^ d = 1 := by
    simp only [z, mul_pow, ← map_pow, ← pow_mul]
    rw [Nat.mul_comm m.val d, Nat.mul_comm l.val d, pow_mul, pow_mul,
      root_primitive.pow_eq_one, one_pow, one_pow, map_one, mul_one]
  have hsum := geom_sum_mul z d
  rw [hpZ, sub_self, mul_eq_zero] at hsum
  have hs := hsum.resolve_right (sub_ne_zero.mpr hz)
  rw [← Fin.sum_univ_eq_sum_range] at hs
  simpa only [z, phase, mul_pow, ← map_pow, ← pow_mul] using hs

noncomputable def phaseMatrix (m : Fin d) : Sq (Fin d) := diagonal (phase m)

theorem phase_inv (m : Fin d) :
    (phaseMatrix m)ᴴ * phaseMatrix m = 1 := by
  rw [phaseMatrix, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simpa using phase_norm m i
  · simp [diagonal, h]

theorem phase_cross_perp {m l : Fin d} (h : m ≠ l) :
    phaseMatrix m * (phaseMatrix l)ᴴ ∈ perp (graphZero (Fin d)) := by
  rw [phaseMatrix, phaseMatrix, diagonal_conjTranspose, diagonal_mul_diagonal,
    mem_perp_graphZero_iff]
  exact ⟨fun i j hij => diagonal_apply_ne _ hij,
    (trace_diagonal _).trans (phase_sum m l h)⟩

theorem tensor_phase_cross_perp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m l : κ → Fin d) (h : m ≠ l) :
    tensor (fun k => phaseMatrix (m k)) * (tensor fun k => phaseMatrix (l k))ᴴ ∈
      perp (power (κ := κ) (graphZero (Fin d))) := by
  obtain ⟨k,hk⟩ : ∃ k, m k ≠ l k := by simpa [funext_iff] using h
  rw [tensor_adjoint, tensor_mul, mem_perp_power]
  intro D
  rw [hs_tensor]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (phase_cross_perp hk _ (D k).property)

/-- The Fourier columns without their common normalization. -/
noncomputable def fourier (d : ℕ) [NeZero d] : Sq (Fin d) := fun j m => phase m j

theorem fourier_gram : (fourier d)ᴴ * fourier d = (d : ℂ) • (1 : Sq (Fin d)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourier, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  by_cases h : j = i
  · subst j
    simp [phase_norm]
  · have h' : i ≠ j := Ne.symm h
    simp only [h', ite_false, mul_zero]
    exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans (phase_sum j i h)

theorem fourier_projector (m : Fin d) :
    outer (fun j => fourier d j m) (fun j => fourier d j m) ∈ graphZero (Fin d) := by
  intro i j
  simp only [outer, fourier, mul_comm _ (conj _), phase_norm]

end Quantum

#print axioms Quantum.tensor_phase_cross_perp
