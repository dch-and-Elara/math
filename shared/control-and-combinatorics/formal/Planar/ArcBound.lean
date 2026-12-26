import Planar.Arcs
import Planar.OperatorBound
import Shorting.Variational

namespace Journal.Planar

open Matrix Journal.KernelBound Journal.Shorting
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical

variable {n I : Type*} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem sum_ortho_projections_le_one (P : I → Mat n) (s : Finset I)
    (hP : ∀ i, (P i).IsHermitian) (hPid : ∀ i, P i * P i = P i)
    (horth : (↑s : Set I).Pairwise (fun i j => P i * P j = 0)) :
    ∑ i ∈ s, P i ≤ 1 := by
  let Q := ∑ i ∈ s, P i
  have hQ : Q.IsHermitian := by
    change Qᴴ = Q
    simp only [Q, Matrix.conjTranspose_sum, (hP _).eq]
  have hQQ : Q * Q = Q := by
    unfold Q
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Matrix.mul_sum, Finset.sum_eq_single i, hPid i]
    · intro j hj hne
      exact horth hi hj (Ne.symm hne)
    · intro h
      exact (h hi).elim
  have hB := Matrix.posSemidef_conjTranspose_mul_self (1 - Q)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ.eq, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    hQQ, sub_self, sub_zero] at hB
  exact Matrix.le_iff.mpr hB

private theorem circle_local_bound {L d : ℝ} (hd : 0 < d)
    (a : I → ℝ) (ha₀ : ∀ i, 0 ≤ a i) (haL : ∀ i, a i < L)
    (r : ℕ) (hpacking : ∀ s : Finset I,
      (↑s : Set I).Pairwise (fun i j => ¬arcConflict L d (a i) (a j)) → s.card ≤ r)
    (P : I → Mat n) (hP : ∀ i, (P i).IsHermitian) (hPid : ∀ i, P i * P i = P i)
    (horth : ∀ i j, i ≠ j → arcConflict L d (a i) (a j) → P i * P j = 0) (i : I) :
    P i * (∑ j, P j) * P i ≤ (r : ℝ) • P i := by
  classical
  let s := Finset.univ.filter (fun j => ¬arcConflict L d (a i) (a j))
  obtain ⟨reps, label, _, hir, hl, hc, hp⟩ := arc_neighborhood_cliques hd a ha₀ haL i
  have his : i ∉ s := by simp [s, arcConflict, hd]
  have hcard := hpacking (insert i reps) hp
  rw [Finset.card_insert_of_notMem hir] at hcard
  have hcount : (1 : ℝ) + (reps.card : ℝ) ≤ (r : ℝ) := by
    rw [add_comm]
    exact_mod_cast hcard
  have hfiber : ∑ j ∈ s, P j = ∑ c ∈ reps, ∑ j ∈ s.filter (fun j => label j = c), P j :=
    (Finset.sum_fiberwise_of_maps_to (fun j hj => hl j hj) P).symm
  have hsum : ∑ j ∈ s, P j ≤ (reps.card : ℝ) • (1 : Mat n) := by
    rw [hfiber]
    calc
      _ ≤ ∑ _ ∈ reps, (1 : Mat n) := by
        apply Finset.sum_le_sum
        intro c _
        apply sum_ortho_projections_le_one P _ hP hPid
        intro j hj k hk hne
        obtain ⟨hjs, hjc⟩ := Finset.mem_filter.mp hj
        obtain ⟨hks, hkc⟩ := Finset.mem_filter.mp hk
        exact horth j k hne (hc j hjs k hks (hjc.trans hkc.symm))
      _ = _ := by simp [Nat.cast_smul_eq_nsmul]
  have hcomp : P i * (∑ j, P j) * P i = P i + P i * (∑ j ∈ s, P j) * P i := by
    calc
      _ = ∑ j, P i * P j * P i := by rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ j ∈ insert i s, P i * P j * P i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hne : i ≠ j := fun h => hj (h ▸ Finset.mem_insert_self _ _)
        have hcon : arcConflict L d (a i) (a j) := by
          by_contra hh
          exact hj (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))
        rw [horth i j hne hcon, Matrix.zero_mul]
      _ = _ := by rw [Finset.sum_insert his, hPid, hPid, Matrix.mul_sum, Matrix.sum_mul]
  have hcomp' := (Matrix.le_iff.mp hsum).conjTranspose_mul_mul_same (P i)
  rw [(hP i).eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hPid] at hcomp'
  have hpi : 0 ≤ P i := by
    exact (by simpa only [(hP i).eq, hPid i] using Matrix.posSemidef_conjTranspose_mul_self (P i)
      : (P i).PosSemidef).nonneg
  rw [hcomp]
  calc
    _ ≤ P i + (reps.card : ℝ) • P i := add_le_add le_rfl (Matrix.le_iff.mpr hcomp')
    _ = (1 + (reps.card : ℝ)) • P i := by rw [add_smul, one_smul]
    _ ≤ _ := smul_le_smul_of_nonneg_right hcount hpi

omit [Fintype I] [DecidableEq I] in
noncomputable def supportProjection (T : Mat n) : Mat n :=
  Matrix.toEuclideanLin.symm (LinearMap.range T.toEuclideanLin).starProjection.toLinearMap

omit [Fintype I] [DecidableEq I] in
private theorem supportProjection_lin (T : Mat n) :
    (supportProjection T).toEuclideanLin =
      (LinearMap.range T.toEuclideanLin).starProjection.toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

omit [Fintype I] [DecidableEq I] in
theorem supportProjection_hermitian (T : Mat n) : (supportProjection T).IsHermitian := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, supportProjection_lin]
  exact LinearMap.isSelfAdjoint_iff'.mp
    ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mp
      (LinearMap.range T.toEuclideanLin).starProjection_isSymmetric)

omit [Fintype I] [DecidableEq I] in
theorem supportProjection_idem (T : Mat n) :
    supportProjection T * supportProjection T = supportProjection T := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul, supportProjection_lin]
  apply LinearMap.ext
  intro x
  change (LinearMap.range T.toEuclideanLin).starProjection
    ((LinearMap.range T.toEuclideanLin).starProjection x) =
    (LinearMap.range T.toEuclideanLin).starProjection x
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

omit [Fintype I] [DecidableEq I] in
theorem supportProjection_supports (T : Mat n) : supportProjection T * T = T := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul, supportProjection_lin]
  apply LinearMap.ext
  intro x
  change (LinearMap.range T.toEuclideanLin).starProjection (T.toEuclideanLin x) =
    T.toEuclideanLin x
  exact Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem supportProjection_orthogonal {T U : Mat n} (ht : T.IsHermitian) (hz : T * U = 0) :
    supportProjection T * supportProjection U = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul, supportProjection_lin, supportProjection_lin, map_zero]
  let S := LinearMap.range T.toEuclideanLin
  let S' := LinearMap.range U.toEuclideanLin
  apply LinearMap.ext
  intro x
  change S.starProjection (S'.starProjection x) = 0
  have hmem : S'.starProjection x ∈ S' := S'.starProjection_apply_mem _
  obtain ⟨v, hv⟩ := hmem
  apply (Submodule.starProjection_apply_eq_zero_iff (K := S)).mpr
  apply (Submodule.mem_orthogonal S _).mpr
  rintro _ ⟨w, rfl⟩
  have hTU : T.toEuclideanLin ∘ₗ U.toEuclideanLin = 0 := by
    rw [← Matrix.toLpLin_mul, hz, map_zero]
  rw [← hv, ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ht.eq, ← LinearMap.comp_apply, hTU, LinearMap.zero_apply]
  simp

/-- The bound uses the packing number of this finite arc family. Orthogonality
is stated as vanishing products. -/
theorem exact_arc_mass_of_packing_bound {L d : ℝ} (hd : 0 < d)
    (a : I → ℝ) (ha₀ : ∀ i, 0 ≤ a i) (haL : ∀ i, a i < L)
    (r : ℕ) (hpacking : ∀ s : Finset I,
      (↑s : Set I).Pairwise (fun i j => ¬arcConflict L d (a i) (a j)) → s.card ≤ r)
    (ρ : Mat n) (τ : I → Mat n) (hρ : ρ.PosSemidef)
    (hτ : ∀ i, (τ i).PosSemidef) (hdom : ∀ i, τ i ≤ ρ)
    (horth : ∀ i j, i ≠ j → arcConflict L d (a i) (a j) → τ i * τ j = 0) :
    steeringMass τ ≤ (r : ℝ) * ρ.trace.re := by
  let P := fun i => supportProjection (τ i)
  have hp (i : I) := supportProjection_hermitian (τ i)
  have hpid (i : I) := supportProjection_idem (τ i)
  have hps (i : I) := supportProjection_supports (τ i)
  have hpo (i j : I) (hne : i ≠ j) (hc : arcConflict L d (a i) (a j)) :=
    supportProjection_orthogonal (hτ i).isHermitian (horth i j hne hc)
  exact exact_mass_of_local_projections ρ τ P (Nat.cast_nonneg _) hρ hτ hdom hp hpid hps
    (circle_local_bound hd a ha₀ haL r hpacking P hp hpid hpo)

/-- The precise family-specific bound of §8.2. -/
theorem exact_arc_mass_packingNumber {L d : ℝ} (hd : 0 < d)
    (a : I → ℝ) (ha₀ : ∀ i, 0 ≤ a i) (haL : ∀ i, a i < L)
    (ρ : Mat n) (τ : I → Mat n) (hρ : ρ.PosSemidef)
    (hτ : ∀ i, (τ i).PosSemidef) (hdom : ∀ i, τ i ≤ ρ)
    (horth : ∀ i j, i ≠ j → arcConflict L d (a i) (a j) → τ i * τ j = 0) :
    steeringMass τ ≤ (arcPackingNumber L d a : ℝ) * ρ.trace.re :=
  exact_arc_mass_of_packing_bound hd a ha₀ haL _ (arcPackingNumber_spec L d a).2
    ρ τ hρ hτ hdom horth

/-- Exact finite §8.2 bound with the geometric packing ceiling. -/
theorem exact_arc_mass {L d : ℝ} (hd : 0 < d) (hdL : d ≤ L)
    (a : I → ℝ) (ha₀ : ∀ i, 0 ≤ a i) (haL : ∀ i, a i < L)
    (ρ : Mat n) (τ : I → Mat n) (hρ : ρ.PosSemidef)
    (hτ : ∀ i, (τ i).PosSemidef) (hdom : ∀ i, τ i ≤ ρ)
    (horth : ∀ i j, i ≠ j → arcConflict L d (a i) (a j) → τ i * τ j = 0) :
    steeringMass τ ≤ (⌊L / d⌋₊ : ℝ) * ρ.trace.re :=
  exact_arc_mass_of_packing_bound hd a ha₀ haL _ (arc_packing_card hd hdL a ha₀ haL)
    ρ τ hρ hτ hdom horth

#print axioms Journal.Planar.exact_arc_mass
#print axioms Journal.Planar.exact_arc_mass_of_packing_bound
#print axioms Journal.Planar.exact_arc_mass_packingNumber

end Journal.Planar
