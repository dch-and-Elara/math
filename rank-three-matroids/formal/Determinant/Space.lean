import Determinant.Line
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Journal.Determinant

open Filter Polynomial
open scoped BigOperators

variable {K I : Type*} [Field K]
variable {r n : ℕ}

/-- An (r)-component vector over the split algebra (K^I). -/
abbrev SplitVector (K I : Type*) (r : ℕ) := Fin r → I → K

/-- Determinants of tuples of vectors in the split algebra. The vectors are entered as rows;
transposing gives the manuscript's column convention with the identical determinant. -/
noncomputable def detValue (v : Fin r → SplitVector K I r) : I → K :=
  Matrix.detRowAlternating v

theorem detValue_eq_column_det (v : Fin r → SplitVector K I r) :
    detValue v = (Matrix.of fun i j => v j i).det := by
  exact (Matrix.det_transpose (Matrix.of v)).symm

@[simp] theorem detValue_apply (v : Fin r → SplitVector K I r) (c : I) :
    detValue v c = (Matrix.of fun i j => v i j c).det :=
  (Pi.evalRingHom (fun _ : I => K) c).map_det (Matrix.of v)

/-- The span of every determinant of (r) vectors belonging to (V). -/
noncomputable def detSpace (V : Submodule K (SplitVector K I r)) :
    Submodule K (I → K) :=
  Submodule.span K (Set.range fun v : Fin r → V => detValue fun i => (v i).val)

/-- Projection to one coordinate of the split algebra. -/
def coordinate (V : Submodule K (SplitVector K I r)) (c : I) :
    V →ₗ[K] (Fin r → K) where
  toFun v i := v.val i c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {V : Submodule K (SplitVector K I (n + 1))}

abbrev Frame (V : Submodule K (SplitVector K I (n + 1))) := Fin n → V

/-- Fix the first (n) vectors and leave the last vector free. -/
noncomputable def lastMap (u : Frame V) : V →ₗ[K] (I → K) where
  toFun z := detValue (Fin.snoc (fun i => (u i).val) z.val)
  map_add' x y := by
    simpa only [Fin.update_snoc_last, detValue, Submodule.coe_add] using
      (Matrix.detRowAlternating (R := I → K)).map_update_add
        (Fin.snoc (fun i => (u i).val) (0 : SplitVector K I (n + 1)))
        (Fin.last n) x.val y.val
  map_smul' t x := by
    simpa only [Fin.update_snoc_last, detValue, Submodule.coe_smul, RingHom.id_apply,
      algebraMap_smul] using
      (Matrix.detRowAlternating (R := I → K)).map_update_smul
        (Fin.snoc (fun i => (u i).val) (0 : SplitVector K I (n + 1)))
        (Fin.last n) (algebraMap K (I → K) t) x.val

theorem lastMap_mem_detSpace (u : Frame V) (z : V) : lastMap u z ∈ detSpace V := by
  apply Submodule.subset_span
  refine ⟨Fin.snoc u z, ?_⟩
  change detValue _ = detValue _
  apply congrArg detValue
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem range_lastMap_le_detSpace (u : Frame V) : LinearMap.range (lastMap u) ≤ detSpace V := by
  rintro _ ⟨z, rfl⟩
  exact lastMap_mem_detSpace u z

theorem update_lastMap (u : Frame V) (i : Fin n) (w : V) (t : K) :
    lastMap (Function.update u i (u i + t • w)) =
      lastMap u + t • lastMap (Function.update u i w) := by
  classical
  ext1 z
  let base : Fin (n + 1) → SplitVector K I (n + 1) := Fin.snoc (fun j => (u j).val) z.val
  have hu (v : V) :
      Fin.snoc (fun j => (Function.update u i v j).val) z.val =
        Function.update base i.castSucc v.val := by
    rw [← Fin.snoc_update]
    congr 1
    exact funext (Function.apply_update (fun _ => Subtype.val) u i v)
  change detValue (Fin.snoc (fun j => (Function.update u i (u i + t • w) j).val) z.val) =
    detValue base + t • detValue (Fin.snoc (fun j => (Function.update u i w j).val) z.val)
  rw [hu, hu]
  change Matrix.detRowAlternating (Function.update base i.castSucc
      ((u i).val + algebraMap K (I → K) t • w.val)) = _
  rw [AlternatingMap.map_update_add, AlternatingMap.map_update_smul]
  rw [show (u i).val = base i.castSucc by simp [base], Function.update_eq_self]
  rfl

/-- With coordinatewise independence, a vector in the kernel is a combination of the
fixed vectors with coefficients in the split algebra. -/
theorem exists_split_combination (u : Frame V) (z : V)
    (hu : ∀ c, LinearIndependent K (fun i => coordinate V c (u i)))
    (hz : lastMap u z = 0) :
    ∃ a : Fin n → I → K, z.val = ∑ i, a i • (u i).val := by
  classical
  have hc (c : I) :
      ∃ a : Fin n → K, coordinate V c z = ∑ i, a i • coordinate V c (u i) := by
    have hdet : (Matrix.of (Fin.snoc (fun i => coordinate V c (u i))
        (coordinate V c z))).det = 0 := by
      have h := congrFun hz c
      change detValue (Fin.snoc _ z.val) c = 0 at h
      rw [detValue_apply] at h
      convert h using 2
      funext i j
      refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [coordinate]
    have hmem : coordinate V c z ∈ Submodule.span K
        (Set.range fun i => coordinate V c (u i)) := by
      by_contra h
      have hli := (hu c).finSnoc h
      let M := Matrix.of (Fin.snoc (fun i => coordinate V c (u i)) (coordinate V c z))
      exact (isUnit_iff_ne_zero.mp
        ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_row_iff_isUnit.mp hli))) hdet
    rw [← Fintype.range_linearCombination, LinearMap.mem_range] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact ⟨a, ha.symm⟩
  choose a ha using hc
  refine ⟨fun i c => a c i, ?_⟩
  funext j c
  simpa [coordinate, Finset.sum_apply, smul_eq_mul] using congrFun (ha c) j

/-- Replacing one fixed vector in a kernel tuple selects the corresponding coefficient
of the split-algebra combination by alternation. -/
theorem replace_lastMap_of_combination (u : Frame V) (z w : V) (i : Fin n)
    (a : Fin n → I → K) (hz : z.val = ∑ j, a j • (u j).val) :
    lastMap (Function.update u i w) z = -(a i * lastMap u w) := by
  classical
  let fixed := fun j => (Function.update u i w j).val
  let f := Matrix.detRowAlternating (n := Fin (n + 1)) (R := I → K)
  let base : Fin (n + 1) → SplitVector K I (n + 1) := Fin.snoc fixed 0
  change f (Fin.snoc fixed z.val) = _
  rw [hz]
  have hadd : f (Fin.snoc fixed (∑ j, a j • (u j).val)) =
      ∑ j, f (Fin.snoc fixed (a j • (u j).val)) := by
    simpa only [base, Fin.update_snoc_last] using
      f.map_update_sum Finset.univ (Fin.last n) (fun j => a j • (u j).val) base
  have hsmul (j : Fin n) : f (Fin.snoc fixed (a j • (u j).val)) =
      a j • f (Fin.snoc fixed (u j).val) := by
    simpa only [base, Fin.update_snoc_last] using
      f.map_update_smul base (Fin.last n) (a j) (u j).val
  rw [hadd]
  rw [Finset.sum_eq_single i]
  · rw [hsmul]
    have hswap :
        Fin.snoc fixed (u i).val =
          Fin.snoc (fun j => (u j).val) w.val ∘ Equiv.swap i.castSucc (Fin.last n) := by
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp [Function.comp_apply, Equiv.swap_apply_right]
      · by_cases hj : j = i
        · subst j
          simp [fixed, Function.comp_apply, Equiv.swap_apply_left]
        · have hji : j.castSucc ≠ i.castSucc := fun h => hj (Fin.castSucc_injective _ h)
          simp [fixed, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hji
            (Fin.castSucc_ne_last j), Function.update_of_ne hj]
    rw [hswap, f.map_swap _ (Fin.castSucc_ne_last i)]
    change a i * (-lastMap u w) = _
    exact mul_neg _ _
  · intro j _ hj
    rw [hsmul j, f.map_eq_zero_of_eq _ (i := j.castSucc) (j := Fin.last n) _
      (Fin.castSucc_ne_last j), smul_zero]
    simp [fixed, Function.update_of_ne hj]
  · simp

end Journal.Determinant
