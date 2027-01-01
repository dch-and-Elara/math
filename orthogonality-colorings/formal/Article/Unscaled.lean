import Article.Extension

namespace OrthoColor
open Finset
open scoped Matrix
noncomputable section
variable {n D : ℕ}

def Solution.unscaled (S : Solution n D) (i j : Fin n) := (n:ℝ)⁻¹ • S.X i j

/-- Coefficients in the original projection, before multiplication by n. -/
theorem Solution.lemma_two (S : Solution n D) (dn : 2 ∣ n) (hn : 8 ≤ n) :
    ∃ B : Fin n → Op D, (∀ i, (B i)ᴴ=B i) ∧
    (∀ i j, i≠j → S.unscaled i j * S.unscaled i j = B i + B j) ∧
    (∑ i, B i) = ((n:ℝ)^2)⁻¹ • (1 : Op D) ∧
    Blocks S (fun i => (n:ℝ)^2 • B i) := by
  obtain ⟨Q,h⟩ := S.blocks dn hn
  refine ⟨fun i => ((n:ℝ)^2)⁻¹ • Q i,?_,?_,?_,?_⟩
  · intro i
    simp [h.herm]
  · intro i j ne
    rw [unscaled,smul_mul_assoc,mul_smul_comm,smul_smul,←sq,←inv_pow,
      h.square i j ne,smul_add]
  · rw [←Finset.smul_sum,h.total]
  · have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simpa only [smul_inv_smul₀ (pow_ne_zero 2 nz)] using h

theorem Coloring.original_coefficients (C : Coloring n D n) (a : Fin n)
    (dn : 4 ∣ n) (hn : 12 ≤ n) (x : Vertex n) (hx : χ univ x = 1) :
    C.P a x = (n:ℝ)⁻¹ • (1 : Op D) + ∑ s ∈ powersetCard 2 (univ : Vertex n),
      χ s x • ((n:ℝ)⁻¹ • (C.solution dn hn a).A s) := by
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h := congrArg (fun Y : Op D => (n:ℝ)⁻¹ • Y) (C.formula a dn hn x hx)
  simp only [inv_smul_smul₀ nz,smul_add,Finset.smul_sum] at h
  rw [h]
  congr 1
  exact sum_congr rfl fun s _ => smul_comm _ _ _

#print axioms Solution.lemma_two
#print axioms Coloring.original_coefficients
end
end OrthoColor
