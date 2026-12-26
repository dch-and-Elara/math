import Shorting.Variational
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace Journal.Shorting

open Matrix
open scoped ComplexOrder InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix is supported on a subspace when its range lies in that subspace. -/
def SupportedOn (A : Mat n) (S : Submodule ℂ (Space n)) : Prop :=
  LinearMap.range A.toEuclideanLin ≤ S

theorem supportedOn_of_vanish {A : Mat n} {S : Submodule ℂ (Space n)}
    (hA : A.IsHermitian) (hzero : ∀ z ∈ Sᗮ, A.toEuclideanLin z = 0) : SupportedOn A S := by
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rintro _ ⟨x, rfl⟩
  rw [← S.orthogonal_orthogonal]
  refine (Sᗮ.mem_orthogonal _).mpr fun z hz => ?_
  rw [← hs z x, hzero z hz, inner_zero_left]

theorem vanish_of_supportedOn {A : Mat n} {S : Submodule ℂ (Space n)}
    (hA : A.IsHermitian) (hS : SupportedOn A S) {z : Space n} (hz : z ∈ Sᗮ) :
    A.toEuclideanLin z = 0 := by
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [hs z (A.toEuclideanLin z)]
  exact (S.mem_orthogonal' z).mp hz _ (hS ⟨_, rfl⟩)

theorem quad_eq_zero_imp {A : Mat n} (hA : A.PosSemidef) {x : Space n}
    (h : quad A x = 0) : A.toEuclideanLin x = 0 := by
  have hz : star (WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x) = 0 := by
    apply Complex.ext
    · simpa only [quad_eq_dot, Complex.zero_re] using h
    · exact hA.isHermitian.im_star_dotProduct_mulVec_self _
  have hm := hA.dotProduct_mulVec_zero_iff.mp hz
  apply WithLp.ofLp_injective
  simpa only [Matrix.ofLp_toLpLin, WithLp.ofLp_zero] using hm

theorem supportedOn_of_loewner {A B : Mat n} {S : Submodule ℂ (Space n)}
    (hA : A.PosSemidef) (hB : B.IsHermitian) (hle : A ≼ B) (hS : SupportedOn B S) :
    SupportedOn A S := by
  apply supportedOn_of_vanish hA.isHermitian
  intro z hz
  apply quad_eq_zero_imp hA
  have hq := quad_le hle z
  have hBz : quad B z = 0 := by simp [quad, vanish_of_supportedOn hB hS hz]
  exact le_antisymm (hBz ▸ hq) (quad_nonneg hA z)

/-- Shorting is the Gram matrix of the factor after projecting away its image
of the orthogonal complement of the support. -/
noncomputable def shorted (A : Mat n) (hA : A.PosSemidef) (S : Submodule ℂ (Space n)) : Mat n :=
  let R := (factor A hA).toEuclideanLin
  gram (residual R (R ∘ₗ Sᗮ.subtype))

theorem shorted_posSemidef (A : Mat n) (hA : A.PosSemidef) (S : Submodule ℂ (Space n)) :
    (shorted A hA S).PosSemidef := gram_posSemidef _

theorem shorted_isLeast (A : Mat n) (hA : A.PosSemidef)
    (S : Submodule ℂ (Space n)) (x : Space n) :
    IsLeast (Set.range fun z : Sᗮ => quad A (x + z.val)) (quad (shorted A hA S) x) := by
  let R := (factor A hA).toEuclideanLin
  let Z := R ∘ₗ Sᗮ.subtype
  have hnorm (z : Sᗮ) : ‖R x + Z z‖ ^ 2 = quad A (x + z.val) := by
    rw [quad_factor hA, map_add]
    rfl
  have hl := residual_isLeast R Z x
  simp_rw [hnorm] at hl
  rw [shorted, quad_gram_map]
  exact hl

theorem shorted_supported (A : Mat n) (hA : A.PosSemidef) (S : Submodule ℂ (Space n)) :
    SupportedOn (shorted A hA S) S := by
  apply supportedOn_of_vanish (shorted_posSemidef A hA S).isHermitian
  intro z hz
  let R := (factor A hA).toEuclideanLin
  let Z := R ∘ₗ Sᗮ.subtype
  have hzR : R z ∈ LinearMap.range Z := ⟨⟨z, hz⟩, rfl⟩
  have hres : residual R Z z = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero hzR
  change (gram (residual R Z)).toEuclideanLin z = 0
  rw [gram_toEuclideanLin, LinearMap.comp_apply, hres, map_zero]

theorem shorted_le (A : Mat n) (hA : A.PosSemidef) (S : Submodule ℂ (Space n)) :
    shorted A hA S ≼ A := by
  apply loewner_of_quad_le (shorted_posSemidef A hA S).isHermitian hA.isHermitian
  intro x
  exact (shorted_isLeast A hA S x).2 ⟨0, by simp⟩

/-- The shorted operator is the largest PSD matrix below the original matrix
whose range lies in the prescribed subspace. -/
theorem le_shorted {B A : Mat n} (hB : B.PosSemidef) (hA : A.PosSemidef)
    {S : Submodule ℂ (Space n)} (hS : SupportedOn B S) (hBA : B ≼ A) :
    B ≼ shorted A hA S := by
  apply loewner_of_quad_le hB.isHermitian (shorted_posSemidef A hA S).isHermitian
  intro x
  obtain ⟨z, hz⟩ := (shorted_isLeast A hA S x).1
  have heq : quad B (x + z.val) = quad B x := by
    have hzero := vanish_of_supportedOn hB.isHermitian hS z.property
    have hin := (S.mem_orthogonal' z.val).mp z.property (B.toEuclideanLin x)
      (hS ⟨x, rfl⟩)
    rw [quad, map_add, hzero, add_zero, inner_add_left, hin, add_zero]
    rfl
  rw [← hz, ← heq]
  exact quad_le hBA _

private abbrev Pair (n : Type*) := WithLp 2 (Space n × Space n)

private noncomputable def pairMap (F G : Space n →ₗ[ℂ] Space n) : Space n →ₗ[ℂ] Pair n :=
  (WithLp.linearEquiv 2 ℂ (Space n × Space n)).symm.toLinearMap ∘ₗ F.prod G

/-- The parallel sum of two positive semidefinite matrices, via the residual
of the two-factor minimization problem. -/
noncomputable def parallelSum (A B : Mat n) (hA : A.PosSemidef) (hB : B.PosSemidef) : Mat n :=
  let RA := (factor A hA).toEuclideanLin
  let RB := (factor B hB).toEuclideanLin
  gram (residual (pairMap 0 RB) (pairMap RA (-RB)))

theorem parallelSum_posSemidef (A B : Mat n) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (parallelSum A B hA hB).PosSemidef := gram_posSemidef _

/-- The quadratic form of the parallel sum is the attained minimum over splits
of the vector, including when either matrix is singular. -/
theorem parallelSum_isLeast (A B : Mat n) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (x : Space n) :
    IsLeast (Set.range fun y : Space n => quad A y + quad B (x - y))
      (quad (parallelSum A B hA hB) x) := by
  let RA := (factor A hA).toEuclideanLin
  let RB := (factor B hB).toEuclideanLin
  let F := pairMap 0 RB
  let Z := pairMap RA (-RB)
  have hnorm (y : Space n) : ‖F x + Z y‖ ^ 2 = quad A y + quad B (x - y) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, quad_factor hA, quad_factor hB]
    change ‖0 + RA y‖ ^ 2 + ‖RB x + -RB y‖ ^ 2 = ‖RA y‖ ^ 2 + ‖RB (x - y)‖ ^ 2
    rw [zero_add, map_sub, sub_eq_add_neg]
  have hy := residual_isLeast F Z x
  simp_rw [hnorm] at hy
  rw [parallelSum, quad_gram_map]
  exact hy

theorem parallelSum_le_left (A B : Mat n) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    parallelSum A B hA hB ≼ A := by
  apply loewner_of_quad_le (parallelSum_posSemidef A B hA hB).isHermitian hA.isHermitian
  intro x
  exact (parallelSum_isLeast A B hA hB x).2 ⟨x, by simp [quad, sub_self]⟩

theorem parallelSum_le_right (A B : Mat n) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    parallelSum A B hA hB ≼ B := by
  apply loewner_of_quad_le (parallelSum_posSemidef A B hA hB).isHermitian hB.isHermitian
  intro x
  exact (parallelSum_isLeast A B hA hB x).2 ⟨0, by simp [quad]⟩

#print axioms shorted_isLeast
#print axioms le_shorted
#print axioms parallelSum_isLeast

end Journal.Shorting
