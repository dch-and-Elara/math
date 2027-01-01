import Wild.Wronskian
noncomputable section
open Module LinearMap
namespace Wild.Inseparable
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
set_option maxHeartbeats 900000

variable {r : ℕ}

def baseLine (K L : Type*) [Field K] [Field L] [Algebra K L] : Submodule K L :=
  Submodule.span K {(1:L)}

def pad (U : Submodule K (Fin r → L)) := range (block U (baseLine K L))

theorem pad_values (U : Submodule K (Fin r → L)) :
    determinants (pad U) = determinants U := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨z,rfl⟩
    let v := fun i => (z i).val
    change (Matrix.of v).det ∈ determinants U
    rw [Matrix.det_succ_column _ 0]
    apply Submodule.sum_mem
    intro i _
    let u : Fin r → U := fun j => ⟨_,(blockMem (z (i.succAbove j)).property).2⟩
    have hm : Wild.det (fun j => (u j).val) ∈ determinants U :=
      Submodule.subset_span ⟨u,rfl⟩
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (blockMem (z i).property).1
    rw [Algebra.smul_def,mul_one] at ha
    rw [mul_assoc, ← map_one (algebraMap K L), ← map_neg, ← map_pow, ← Algebra.smul_def]
    apply Submodule.smul_mem
    simp only [Fin.succAbove_zero,Matrix.of_apply,v]
    rw [← ha, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hm
  · rintro _ ⟨z,rfl⟩
    let a : baseLine K L := ⟨1,Submodule.subset_span (Set.mem_singleton _)⟩
    let w : Fin (r+1) → pad U := Fin.cons
      ⟨block U _ (a,0),(a,0),rfl⟩ (fun i => ⟨block U _ (0,z i),(0,z i),rfl⟩)
    apply Submodule.subset_span
    refine ⟨w,?_⟩
    dsimp only
    have he : (fun i => (w i).val) = Fin.cons (Fin.cons (1:L) (0 : Fin r → L))
        (fun i => Fin.cons 0 (z i).val) := by
      funext i; cases i using Fin.cases <;> simp [w,block,a]
    rw [he,splitValue,one_mul]

def tower (d : Derivation K L L) : (n : ℕ) → Submodule K (Fin (2+n) → L)
  := Nat.rec (motive := fun n => Submodule K (Fin (2+n) → L)) (plane d) (fun _ U => pad U)

omit [FiniteDimensional K L] in
theorem tower_succ (d : Derivation K L L) (n : ℕ) : tower d (n+1) = pad (tower d n) := rfl

theorem tower_data (d : Derivation K L L) (n : ℕ) :
    determinants (tower d n) = determinants (plane d) ∧
    finrank K (tower d n) = finrank K L + n := by
  induction n with
  | zero => exact ⟨rfl,finrank_range_of_inj (point_inj d)⟩
  | succ n ih =>
    rw [tower_succ,pad_values,ih.1]
    refine ⟨rfl,(blockRank (tower d n) (baseLine K L)).trans ?_⟩
    rw [ih.2,baseLine,finrank_span_singleton one_ne_zero]
    omega

def liftPlane (L : Type*) [Field L] : (n : ℕ) → (Fin 2 → L) →ₗ[L] (Fin (2+n) → L)
  := Nat.rec (motive := fun n => (Fin 2 → L) →ₗ[L] (Fin (2+n) → L))
    LinearMap.id (fun _ f => {
    toFun := fun v => Fin.cons 0 (f v)
    map_add' := by intro x y; funext i; cases i using Fin.cases <;> simp
    map_smul' := by intro a x; funext i; cases i using Fin.cases <;> simp })

theorem lift_succ (n : ℕ) (v : Fin 2 → L) :
    liftPlane L (n+1) v = Fin.cons 0 (liftPlane L n v) := rfl

theorem lift_inj (n : ℕ) : Function.Injective (liftPlane L n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro x y h
    apply ih
    funext i
    simpa [lift_succ] using congrFun h i.succ

omit [FiniteDimensional K L] in
theorem lift_mem (d : Derivation K L L) (n : ℕ) (x : L) :
    liftPlane L n (point d x) ∈ tower d n := by
  induction n with
  | zero => exact ⟨x,rfl⟩
  | succ n ih =>
    rw [tower_succ]
    exact ⟨(0,⟨_,ih⟩),rfl⟩

end Wild.Inseparable
