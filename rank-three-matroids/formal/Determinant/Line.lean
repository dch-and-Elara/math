import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Filter.Cofinite

namespace Journal.Determinant

open Filter Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- Every polynomial with at least one nonzero evaluation is nonzero off a finite set. -/
theorem eventually_eval_ne_zero {p : K[X]} {t : K} (ht : p.eval t ≠ 0) :
    ∀ᶠ s in cofinite, p.eval s ≠ 0 := by
  have hp : p ≠ 0 := by
    rintro rfl
    exact ht (by simp)
  exact (Polynomial.finite_setOfPred_isRoot hp).eventually_cofinite_notMem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of a matrix whose entries are affine polynomials. -/
noncomputable def lineDet (a b : Matrix ι ι K) : K[X] :=
  (Matrix.of fun i j => C (a i j) + X * C (b i j)).det

@[simp] theorem eval_lineDet (a b : Matrix ι ι K) (t : K) :
    (lineDet a b).eval t = (a + t • b).det := by
  unfold lineDet
  rw [show Polynomial.eval t = Polynomial.evalRingHom t from rfl, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact mul_comm _ _

section Modules

variable {E : Type*} [AddCommGroup E] [Module K E]
variable {W : Type*} [AddCommGroup W] [Module K W]

/-- A predicate that, whenever it holds at one point of a line, holds at all but finitely
many points of that line. The witness is allowed to be at either endpoint. -/
def CofiniteOnLines (P : E → Prop) : Prop :=
  ∀ x y : E, (∃ t : K, P (x + t • y)) → ∀ᶠ t : K in cofinite, P (x + t • y)

theorem CofiniteOnLines.and {P Q : E → Prop}
    (hP : CofiniteOnLines (K := K) P) (hQ : CofiniteOnLines (K := K) Q) :
    CofiniteOnLines (K := K) (fun x => P x ∧ Q x) := by
  rintro x y ⟨t, htP, htQ⟩
  exact (hP x y ⟨t, htP⟩).and (hQ x y ⟨t, htQ⟩)

theorem CofiniteOnLines.exists_and [Infinite K] {P Q : E → Prop}
    (hP : CofiniteOnLines (K := K) P) (hQ : CofiniteOnLines (K := K) Q)
    (eP : ∃ x, P x) (eQ : ∃ x, Q x) : ∃ x, P x ∧ Q x := by
  obtain ⟨x, hx⟩ := eP
  obtain ⟨y, hy⟩ := eQ
  have hp := hP x (y - x) ⟨0, by simpa using hx⟩
  have hq := hQ x (y - x) ⟨1, by simpa [add_comm x] using hy⟩
  obtain ⟨t, ht⟩ := (hp.and hq).exists
  exact ⟨_, ht⟩

theorem CofiniteOnLines.finite_intersection [Infinite K] {J : Type*} [Fintype J]
    (P : J → E → Prop) (hP : ∀ j, CofiniteOnLines (K := K) (P j))
    (eP : ∀ j, ∃ x, P j x) :
    CofiniteOnLines (K := K) (fun x => ∀ j, P j x) ∧ (∃ x, ∀ j, P j x) := by
  classical
  have h (s : Finset J) :
      CofiniteOnLines (K := K) (fun x => ∀ j ∈ s, P j x) ∧
        (∃ x, ∀ j ∈ s, P j x) := by
    induction s using Finset.induction_on with
    | empty =>
      constructor
      · intro x y _
        exact Eventually.of_forall (by simp)
      · exact ⟨0, by simp⟩
    | @insert j s hj ih =>
      simpa only [Finset.forall_mem_insert] using
        And.intro ((hP j).and ih.1) ((hP j).exists_and ih.1 (eP j) ih.2)
  simpa using h Finset.univ

/-- A finite family independent at one specialization of an affine line is independent
at all but finitely many specializations. -/
theorem eventually_linearIndependent {J : Type*} [Fintype J]
    {a b : J → W} {t : K} (ht : LinearIndependent K (fun i => a i + t • b i)) :
    ∀ᶠ s : K in cofinite, LinearIndependent K (fun i => a i + s • b i) := by
  classical
  let f := Fintype.linearCombination K (fun i => a i + t • b i)
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ht.fintypeLinearCombination_injective)
  let A : Matrix J J K := Matrix.of fun i j => g (a i) j
  let B : Matrix J J K := Matrix.of fun i j => g (b i) j
  have hrow (s : K) (i : J) : (A + s • B) i = g (a i + s • b i) := by
    funext j
    simp [A, B, Matrix.add_apply, smul_eq_mul]
  have hAt : A + t • B = 1 := by
    ext i j
    have hgi := LinearMap.congr_fun hg (Pi.single i 1)
    rw [show (A + t • B) i j = g (a i + t • b i) j from congrFun (hrow t i) j]
    by_cases hij : i = j
    · subst j
      simpa [f, Fintype.linearCombination_apply_single, Matrix.one_apply]
        using congrFun hgi i
    · simpa [f, Fintype.linearCombination_apply_single, Matrix.one_apply, Pi.single_apply,
        hij, Ne.symm hij] using congrFun hgi j
  have hdet : (lineDet A B).eval t ≠ 0 := by simp [hAt]
  filter_upwards [eventually_eval_ne_zero hdet] with s hs
  rw [eval_lineDet] at hs
  have hli : LinearIndependent K (fun i => (A + s • B) i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hs
  simp_rw [hrow] at hli
  exact LinearIndependent.of_comp g hli

/-- If the rank at zero is maximal along a line of linear maps, the direction of
the line maps the kernel at zero into the image at zero. -/
theorem direction_maps_ker_to_range [Infinite K]
    (A B : E →ₗ[K] W) [Module.Finite K W]
    (hmax : ∀ᶠ t : K in cofinite, Module.finrank K (LinearMap.range (A + t • B)) ≤
      Module.finrank K (LinearMap.range A))
    {z : E} (hz : A z = 0) : B z ∈ LinearMap.range A := by
  classical
  by_contra hz'
  let n := Module.finrank K (LinearMap.range A)
  let basis := Module.finBasis K (LinearMap.range A)
  choose lift hlift using fun i : Fin n => (basis i).property
  have hbase : LinearIndependent K (fun i : Fin n => A (lift i)) := by
    simp_rw [hlift]
    exact basis.linearIndependent.map' (LinearMap.range A).subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hspan : Submodule.span K (Set.range fun i : Fin n => A (lift i)) ≤
      LinearMap.range A := Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact ⟨lift i, rfl⟩)
  have hstart := hbase.finSnoc (fun h => hz' (hspan h))
  let u : Fin (n + 1) → W := Fin.snoc (fun i => A (lift i)) (B z)
  let v : Fin (n + 1) → W := Fin.snoc (fun i => B (lift i)) 0
  have hzero : LinearIndependent K (fun i => u i + (0 : K) • v i) := by
    simpa [u] using hstart
  obtain ⟨t, hli, ht, htmax⟩ :=
    ((eventually_linearIndependent hzero).and ((eventually_cofinite_ne 0).and hmax)).exists
  have hrange (i : Fin (n + 1)) : u i + t • v i ∈ LinearMap.range (A + t • B) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine ⟨t⁻¹ • z, ?_⟩
      simp [u, v, hz, smul_smul, ht]
    · exact ⟨lift j, by simp [u, v]⟩
  let w (i : Fin (n + 1)) : LinearMap.range (A + t • B) := ⟨_, hrange i⟩
  have hw : LinearIndependent K w :=
    LinearIndependent.of_comp (LinearMap.range (A + t • B)).subtype hli
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  exact (Nat.not_succ_le_self n) (hcard.trans htmax)

#print axioms direction_maps_ker_to_range

end Modules
end Journal.Determinant
