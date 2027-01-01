import Wild.Symbols
import Weights.WeightedSpace
noncomputable section
namespace Wild
open Module Journal.Weights
variable {K L G E : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup G] [Fintype G]
  {r : ℕ}
set_option maxHeartbeats 900000

namespace Labels
variable (b : Labels K L G)
def col (v : E → Fin r → K) (w : E → G) (e : E) : Fin r → L :=
  fun j => b.u (w e) * algebraMap K L (v e j)

def space (v : E → Fin r → K) (w : E → G) :=
  Submodule.span K (Set.range (b.col v w))

def readCols : (Fin r → L) →ₗ[K] (G → Fin r → K) where
  toFun x g i := b.u.equivFun (x i) g
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

theorem dims (v : E → Fin r → K) (w : E → G) :
    finrank K (b.space v w) = fibreRankSum v (singletonLists w) := by
  classical
  have hi : Function.Injective (b.readCols (r := r)) := by
    intro x y h
    funext i
    exact b.u.equivFun.injective (funext fun g => congrFun (congrFun h g) i)
  have he (e : E) : b.readCols (b.col v w e) =
      coefficientColumns (weightedColumn v w e) := by
    rw [coefficientColumns_weighted]
    funext g i
    change b.u.equivFun (b.u (w e) * algebraMap K L (v e i)) g = _
    rw [mul_comm, ← Algebra.smul_def, map_smul, Pi.smul_apply, Basis.equivFun_self]
    by_cases hg : g = w e
    · subst g; simp
    · simp [hg,Ne.symm hg,Pi.single_eq_of_ne]
  rw [← finrank_weightedSpace v w,
    (Submodule.equivMapOfInjective _ hi (b.space v w)).finrank_eq,
    (Submodule.equivMapOfInjective _ coefficientColumns_injective (weightedSpace v w)).finrank_eq,
    space,weightedSpace,Submodule.map_span,Submodule.map_span,← Set.range_comp,← Set.range_comp,
    show b.readCols ∘ b.col v w = coefficientColumns ∘ weightedColumn v w from funext he]

theorem value (v : E → Fin r → K) (w : E → G) (p : Fin r → E) :
    ∃ a : K, a ≠ 0 ∧ det (b.col v w ∘ p) =
      (a * (basisMatrix v p).det) • b.u (∑ i, w (p i)) := by
  obtain ⟨a,ha,he⟩ := b.prod Finset.univ (fun i => w (p i))
  refine ⟨a,ha,?_⟩
  change (Matrix.of fun i j => b.u (w (p i)) *
    ((basisMatrix v p).transpose.map (algebraMap K L)) i j).det = _
  rw [Matrix.det_mul_column, he]
  change (a • b.u (∑ i,w (p i))) *
    ((algebraMap K L).mapMatrix (basisMatrix v p).transpose).det = _
  rw [← RingHom.map_det,Matrix.det_transpose, mul_comm, ← Algebra.smul_def, smul_smul,mul_comm]

theorem inside (v : E → Fin r → K) (w : E → G) (z : Fin r → Fin r → L)
    (hz : ∀ i, z i ∈ b.space v w) : det z ∈ b.supported (singleBasisSums v w) := by
  classical
  simp only [space,← Finsupp.range_linearCombination,LinearMap.mem_range,
    Finsupp.linearCombination_apply,Finsupp.sum] at hz
  choose c hc using hz
  let d := (Matrix.detRowAlternating (n := Fin r) (R := L)).toMultilinearMap.restrictScalars K
  let D := b.supported (singleBasisSums v w)
  change d z ∈ D
  rw [show z = fun i => ∑ j ∈ (c i).support, c i j • b.col v w j from
    funext fun i => (hc i).symm, d.map_sum_finset]
  refine D.sum_mem fun p _ => ?_
  rw [d.map_smul_univ]
  apply D.smul_mem
  change det (b.col v w ∘ p) ∈ D
  obtain ⟨a,_,he⟩ := b.value v w p
  rw [he]
  by_cases hb : IsColumnBasis v p
  · exact D.smul_mem _ (Submodule.subset_span ⟨_,⟨p,hb,rfl⟩,rfl⟩)
  · change ¬ (basisMatrix v p).det ≠ 0 at hb
    rw [not_not.mp hb,mul_zero,zero_smul]; exact D.zero_mem

include b in
theorem bound [Infinite K] (v : E → Fin r → K) (w : E → G)
    (hr : 0 < r) (hs : Aperiodic (singleBasisSums v w)) :
    1 + fibreRankSum v (singletonLists w) ≤ (singleBasisSums v w).ncard + r := by
  let : Module.Finite K L := Module.Finite.of_basis b.u
  rw [add_comm,← b.dims,← b.dim]
  apply detBound hr (b.inside v w)
  intro c hc
  apply b.stab hs
  rintro _ ⟨p,hp,rfl⟩
  have h := hc (b.col v w ∘ p) (fun i => Submodule.subset_span ⟨p i,rfl⟩)
  obtain ⟨a,ha,he⟩ := b.value v w p
  rw [he,mul_smul_comm] at h
  have hh := (b.supported (singleBasisSums v w)).smul_mem (a*(basisMatrix v p).det)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero ha hp), one_smul] at hh

end Labels
end Wild
