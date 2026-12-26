import Shorting.Caps

namespace Journal.Shorting

open Matrix
open scoped BigOperators ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Compression by a Hermitian matrix; in §7.2 it is a projection. -/
def compress (P B : Mat n) : Mat n := P * B * P

/-- The complement compression, denoted by L in §7.2. -/
def leakage (P B : Mat n) : Mat n := compress (1 - P) B

omit [DecidableEq n] in
theorem compress_posSemidef {P B : Mat n} (hP : P.IsHermitian) (hB : B.PosSemidef) :
    (compress P B).PosSemidef := by
  simpa only [hP.eq, compress] using hB.conjTranspose_mul_mul_same P

theorem leakage_posSemidef {P B : Mat n} (hP : P.IsHermitian) (hB : B.PosSemidef) :
    (leakage P B).PosSemidef :=
  compress_posSemidef (Matrix.isHermitian_one.sub hP) hB

theorem compress_supported (P B : Mat n) :
    SupportedOn (compress P B) (LinearMap.range P.toEuclideanLin) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(B * P).toEuclideanLin x, ?_⟩
  apply WithLp.ofLp_injective
  simp only [Matrix.ofLp_toLpLin, mulVec_mulVec, compress, mul_assoc]

private theorem quad_compress {P : Mat n} (hP : P.IsHermitian) (B : Mat n) (x : Space n) :
    quad (compress P B) x = quad B (P.toEuclideanLin x) := by
  simpa only [hP.eq, compress] using quad_congruence B P x

/-- The per-row bound that makes the same reference matrix work for all cells. -/
theorem compress_le_with_leakage {P B : Mat n} (hP : P.IsHermitian) (hB : B.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) :
    compress P B ≼ (1 + γ) • B + (1 + γ⁻¹) • leakage P B := by
  have h₁ : 0 ≤ 1 + γ := add_nonneg zero_le_one hγ.le
  have h₂ : 0 ≤ 1 + γ⁻¹ := add_nonneg zero_le_one (inv_nonneg.mpr hγ.le)
  apply loewner_of_quad_le (compress_posSemidef hP hB).isHermitian
    ((hB.smul h₁).add ((leakage_posSemidef hP hB).smul h₂)).isHermitian
  intro x
  simp only [quad_compress hP, quad_add, quad_smul, leakage,
    quad_compress (Matrix.isHermitian_one.sub hP), quad_factor hB]
  let R := (factor B hB).toEuclideanLin
  have h := norm_add_sq_le hγ (R x) (-R ((1 - P).toEuclideanLin x))
  have hsub : (1 - P).toEuclideanLin x = x - P.toEuclideanLin x := by
    rw [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply]
  have hsum : R x + -R ((1 - P).toEuclideanLin x) = R (P.toEuclideanLin x) := by
    rw [← map_neg, ← map_add, ← sub_eq_add_neg, hsub, sub_sub_cancel]
  rw [hsum, norm_neg] at h
  exact h

section Common

variable {ι : Type*} [Fintype ι]

/-- The explicit common reference in §7.2. Each retained row contributes its
complement compression exactly once. -/
noncomputable def commonReference (γ : ℝ) (ρ : Mat n) (P B : ι → Mat n) : Mat n :=
  (1 + γ) • ρ + (1 + γ⁻¹) • ∑ i, leakage (P i) (B i)

theorem commonReference_posSemidef (ρ : Mat n) (hρ : ρ.PosSemidef)
    (P B : ι → Mat n) (hP : ∀ i, (P i).IsHermitian) (hB : ∀ i, (B i).PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) : (commonReference γ ρ P B).PosSemidef := by
  apply (hρ.smul (add_nonneg zero_le_one hγ.le)).add
  apply Matrix.PosSemidef.smul
  · exact Matrix.posSemidef_sum Finset.univ (fun i _ => leakage_posSemidef (hP i) (hB i))
  · exact add_nonneg zero_le_one (inv_nonneg.mpr hγ.le)

theorem le_commonReference (ρ : Mat n) (hρ : ρ.PosSemidef)
    (P B : ι → Mat n) (hP : ∀ i, (P i).IsHermitian) (hB : ∀ i, (B i).PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) : ρ ≼ commonReference γ ρ P B := by
  apply loewner_of_quad_le hρ.isHermitian
    (commonReference_posSemidef ρ hρ P B hP hB hγ).isHermitian
  intro x
  have hsum : 0 ≤ quad (∑ i, leakage (P i) (B i)) x :=
    quad_nonneg (Matrix.posSemidef_sum Finset.univ
      (fun i _ => leakage_posSemidef (hP i) (hB i))) x
  simp only [commonReference, quad_add, quad_smul]
  calc
    quad ρ x = 1 * quad ρ x := (one_mul _).symm
    _ ≤ (1 + γ) * quad ρ x :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hγ.le) (quad_nonneg hρ x)
    _ ≤ (1 + γ) * quad ρ x + (1 + γ⁻¹) * quad (∑ i, leakage (P i) (B i)) x :=
      le_add_of_nonneg_right (mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr hγ.le)) hsum)

theorem compress_le_commonReference (ρ : Mat n) (hρ : ρ.PosSemidef)
    (P B : ι → Mat n) (hP : ∀ i, (P i).IsHermitian) (hB : ∀ i, (B i).PosSemidef)
    (hdom : ∀ i, B i ≼ ρ) {γ : ℝ} (hγ : 0 < γ) (i : ι) :
    compress (P i) (B i) ≼ commonReference γ ρ P B := by
  apply loewner_trans (compress_le_with_leakage (hP i) (hB i) hγ)
  have h₁ : 0 ≤ 1 + γ := add_nonneg zero_le_one hγ.le
  have h₂ : 0 ≤ 1 + γ⁻¹ := add_nonneg zero_le_one (inv_nonneg.mpr hγ.le)
  apply loewner_of_quad_le
    (((hB i).smul h₁).add ((leakage_posSemidef (hP i) (hB i)).smul h₂)).isHermitian
    (commonReference_posSemidef ρ hρ P B hP hB hγ).isHermitian
  intro x
  simp only [commonReference, quad_add, quad_smul, quad_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (quad_le (hdom i) x) h₁) ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ => quad_nonneg (leakage_posSemidef (hP j) (hB j)) x)
      (Finset.mem_univ i)) h₂

end Common

section Cells

variable {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]

/-- Simultaneous matrix construction in §7.2. The common enlargement is the explicit
one in the manuscript. The same enlargement is used before shorting at every cell,
with the three `caps` bounds holding for every retained bin. -/
theorem common_projected_caps (ρ : Mat n) (hρ : ρ.PosSemidef)
    (P : I → Mat n) (B : ∀ i, J i → Mat n) (p : ∀ i, J i → ℝ)
    {γ p₀ : ℝ} (hγ : 0 < γ) (hp₀ : 0 < p₀)
    (hP : ∀ i, (P i).IsHermitian) (hB : ∀ i j, (B i j).PosSemidef)
    (hdom : ∀ i j, B i j ≼ ρ) (hp : ∀ i j, p₀ ≤ p i j) :
    ∃ (ρ' : Mat n) (hρ' : ρ'.PosSemidef),
      ρ' = commonReference γ ρ (fun k : Sigma J => P k.1) (fun k => B k.1 k.2) ∧
      ρ ≼ ρ' ∧
      (∀ i j, compress (P i) (B i j) ≼ ρ') ∧
      ∃ τ : I → Mat n, ∀ i,
        (τ i).PosSemidef ∧ SupportedOn (τ i) (LinearMap.range (P i).toEuclideanLin) ∧
        τ i ≼ shorted ρ' hρ' (LinearMap.range (P i).toEuclideanLin) ∧
        τ i ≼ (γ * p₀)⁻¹ • weightedRows (p i) (fun j => compress (P i) (B i j)) ∧
        ∀ j, compress (P i) (B i j) ≼ (1 + γ) • τ i := by
  classical
  let pAll (k : Sigma J) := P k.1
  let bAll (k : Sigma J) := B k.1 k.2
  have hPAll (k : Sigma J) : (pAll k).IsHermitian := hP k.1
  have hBAll (k : Sigma J) : (bAll k).PosSemidef := hB k.1 k.2
  let ρ' := commonReference γ ρ pAll bAll
  have hρ' : ρ'.PosSemidef := commonReference_posSemidef ρ hρ pAll bAll hPAll hBAll hγ
  have hrows (i : I) (j : J i) : compress (P i) (B i j) ≼ ρ' :=
    compress_le_commonReference ρ hρ pAll bAll hPAll hBAll (fun k => hdom k.1 k.2) hγ ⟨i, j⟩
  refine ⟨ρ', hρ', rfl, le_commonReference ρ hρ pAll bAll hPAll hBAll hγ, hrows, ?_⟩
  have hcell (i : I) := caps_of_dominated_rows ρ' hρ' (LinearMap.range (P i).toEuclideanLin)
    (fun j => compress (P i) (B i j)) (p i) hγ hp₀ (hp i)
    (fun j => compress_posSemidef (hP i) (hB i j)) (hrows i) (fun j => compress_supported _ _)
  choose τ hτ using hcell
  exact ⟨τ, fun i => ⟨(hτ i).1, (hτ i).2.1, (hτ i).2.2.2⟩⟩

end Cells

#print axioms compress_le_with_leakage
#print axioms common_projected_caps

end Journal.Shorting
