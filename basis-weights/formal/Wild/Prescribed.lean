import Wild.Stabilizer

/-! A sharp extremal form of the determinant inequality for a prescribed space. -/
noncomputable section
open Module LinearMap
namespace Wild.Prescribed
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable (D : Submodule K L) (n : ℕ)

def insert : (D × (Fin n → scalars L D)) →ₗ[K] (Fin (n+1) → L) where
  toFun p := Fin.cons (p.1 : L) (fun j : Fin n => (p.2 j : L))
  map_add' p q := by ext i; cases i using Fin.cases <;> simp
  map_smul' c p := by ext i; cases i using Fin.cases <;> simp

theorem inj : Function.Injective (insert D n) := by
  intro p q h
  refine Prod.ext (Subtype.ext ?_) (funext fun j => Subtype.ext ?_)
  · simpa [insert] using congrFun h 0
  · simpa [insert] using congrFun h j.succ

def box := LinearMap.range (insert D n)

theorem mem (x : Fin (n+1) → L) :
    x ∈ box D n ↔ x 0 ∈ D ∧ ∀ j : Fin n, x j.succ ∈ scalars L D := by
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    simp [insert]
  · rintro ⟨a,b⟩
    refine ⟨(⟨x 0,a⟩,fun j => ⟨x j.succ,b j⟩),?_⟩
    ext i; cases i using Fin.cases <;> simp [insert]

theorem size : finrank K (box D n) = finrank K D + n * finrank K (scalars L D) := by
  unfold box
  rw [LinearMap.finrank_range_of_inj (inj D n), Module.finrank_prod,
    Module.finrank_pi_fintype]
  simp

theorem values : determinants (box D n) = D := by
  classical
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨z,rfl⟩
    change (Matrix.of fun i => (z i).val).det ∈ D
    rw [Matrix.det_apply]
    apply D.sum_mem
    intro σ _
    rw [Units.smul_def, Fin.prod_univ_succ, mul_comm]
    apply D.toAddSubgroup.zsmul_mem
    apply acts (L := L)
    · apply prod_mem
      intro j _
      exact ((mem D n _).mp (z (σ j.succ)).property).2 j
    · exact ((mem D n _).mp (z (σ 0)).property).1
  · intro a ha
    let w : Fin (n+1) → L := Fin.cons a (fun _ => 1)
    have h (i : Fin (n+1)) : Matrix.diagonal w i ∈ box D n := by
      rw [mem]
      constructor
      · by_cases e : i = 0 <;> simp [w,e,ha]
      · intro j
        by_cases e : i = j.succ <;> simp [w,e]
    refine Submodule.subset_span ⟨fun i => ⟨_,h i⟩,?_⟩
    change (Matrix.diagonal w).det = a
    simp [Matrix.det_diagonal,Fin.prod_univ_succ,w]

theorem sharp :
    IsGreatest {m : ℕ | ∃ V : Submodule K (Fin (n+1) → L), determinants V = D ∧
      finrank K V = m} (finrank K D + n * finrank K (scalars L D)) := by
  refine ⟨⟨box D n,values D n,size D n⟩,?_⟩
  rintro _ ⟨V,rfl,rfl⟩
  let F := scalars L (determinants V)
  have hh : V ≤ (Submodule.span F (V : Set (Fin (n+1) → L))).restrictScalars K :=
    fun _ hx => Submodule.subset_span hx
  have ht := stability V (Nat.succ_pos n)
  dsimp only at ht
  rw [Nat.succ_mul, ← Nat.add_assoc] at ht
  exact le_trans (Submodule.finrank_mono hh) (Nat.le_of_add_le_add_right ht)
/-- At maximal dimension, an admissible column space is already stable under
    the stabilizer field of its prescribed determinant space. -/
theorem saturated (V : Submodule K (Fin (n+1) → L)) (h : determinants V = D)
    (m : finrank K V = finrank K D + n * finrank K (scalars L D)) :
    V = (Submodule.span (scalars L D) (V : Set (Fin (n+1) → L))).restrictScalars K := by
  subst D
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · exact fun _ hx => Submodule.subset_span hx
  rw [m]
  have ht := stability V (Nat.succ_pos n)
  dsimp only at ht
  rw [Nat.succ_mul, ← Nat.add_assoc] at ht
  exact Nat.le_of_add_le_add_right ht


/-- The sharp upper bound for each prescribed determinant space, for any positive r. -/
theorem maximum_dimension {r : ℕ} (hr : 0 < r) :
    IsGreatest {m : ℕ | ∃ V : Submodule K (Fin r → L), determinants V = D ∧
      finrank K V = m} (finrank K D + (r - 1) * finrank K (scalars L D)) := by
  cases r with
  | zero => exact False.elim ((lt_irrefl _) hr)
  | succ k => exact sharp D k

/-- Every maximizer is linear over the stabilizer field of D. -/
theorem maximizer_span {r : ℕ} (hr : 0 < r) (V : Submodule K (Fin r → L))
    (h : determinants V = D)
    (m : finrank K V = finrank K D + (r - 1) * finrank K (scalars L D)) :
    V = (Submodule.span (scalars L D) (V : Set (Fin r → L))).restrictScalars K := by
  cases r with
  | zero => exact False.elim ((lt_irrefl _) hr)
  | succ k => exact saturated D k V h m

end Wild.Prescribed
