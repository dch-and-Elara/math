import Wild.Cross
import Determinant.Line

noncomputable section
open Module LinearMap
namespace Wild
variable {K L E : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup E] [Module K E] [Module L E] [IsScalarTower K L E]
  [FiniteDimensional K L] [FiniteDimensional K E]

set_option maxHeartbeats 800000

open Filter Journal.Determinant
variable {j : ℕ} {V : Submodule K E}

def comb (L : Type*) [Field L] [Algebra K L] [Module L E] [IsScalarTower K L E]
    (x : Fin j → V) : (Fin j → L) →ₗ[K] E where
  toFun a := ∑ i, a i • (x i : E)
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [smul_assoc, Finset.smul_sum]

def frame (L : Type*) [Field L] [Algebra K L] [Module L E] [IsScalarTower K L E]
    (x : Fin j → V) := V ⊔ range (comb L x)

def test (L : Type*) [Field L] [Algebra K L] [Module L E] [IsScalarTower K L E]
    (x : Fin j → V) := V.mkQ.comp (comb L x)

omit [FiniteDimensional K L] in
theorem fdim (x : Fin j → V) :
    finrank K (frame L x) = finrank K V + finrank K (range (test L x)) :=
  rankSup V (comb L x)

omit [FiniteDimensional K L] [FiniteDimensional K E] in
theorem inFrame {x : Fin j → V} {z : E} : z ∈ frame L x ↔
    V.mkQ z ∈ range (test L x) := by
  constructor
  · intro h
    obtain ⟨u,hu,_,⟨a,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨a, by simp [test, hu]⟩
  · rintro ⟨a,ha⟩
    exact Submodule.mem_sup.mpr ⟨_, (Submodule.Quotient.eq V).mp (Eq.symm ha),
      _,⟨a,rfl⟩,sub_add_cancel _ _⟩

omit [FiniteDimensional K L] [FiniteDimensional K E] in
theorem inRay (x : Fin j → V) (c : L) (a : Fin j → L) :
    c • comb L x a ∈ frame L x := by
  refine Submodule.mem_sup_right ⟨fun i => c * a i, ?_⟩
  simp [comb, Finset.smul_sum, mul_smul]

theorem stabilizes {x : Fin j → V} {c : L} (hc : ∀ v : V, c • (v:E) ∈ frame L x) :
    c ∈ scalars L (frame L x) := by
  intro z hz
  obtain ⟨u,hu,_,⟨a,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  rw [smul_add]
  exact (frame L x).add_mem (hc ⟨u,hu⟩) (inRay x c a)

omit [FiniteDimensional K L] [FiniteDimensional K E] in
theorem step (x : Fin j → V) (v : V) :
    frame L (Fin.cons v x : Fin (j+1) → V) = frame L x ⊔ range (ray K L (v:E)) := by
  apply le_antisymm
  · refine sup_le (le_sup_left.trans le_sup_left) ?_
    rintro _ ⟨a,rfl⟩
    have he : comb L (Fin.cons v x : Fin (j+1) → V) a =
        a 0 • (v:E) + comb L x (fun i => a i.succ) := by simp [comb, Fin.sum_univ_succ]
    rw [he, add_comm]
    exact Submodule.add_mem_sup (show comb L x _ ∈ frame L x from
      Submodule.mem_sup_right ⟨_,rfl⟩) ⟨a 0,rfl⟩
  · refine sup_le (sup_le le_sup_left ?_) ?_
    · rintro _ ⟨a,rfl⟩
      refine Submodule.mem_sup_right ⟨Fin.cons 0 a, ?_⟩
      simp [comb, Fin.sum_univ_succ]
    · rintro _ ⟨a,rfl⟩
      refine Submodule.mem_sup_right ⟨Fin.cons a 0, ?_⟩
      simp [comb, ray, Fin.sum_univ_succ]

omit [FiniteDimensional K L] [FiniteDimensional K E] in
theorem shift (x : Fin j → V) (v : V) (i : Fin j) (t : K) (a : Fin j → L) :
    comb L (x + t • (Pi.single i v : Fin j → V)) a =
      comb L x a + t • (a i • (v:E)) := by
  simp only [comb, coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, Submodule.coe_add,
    Submodule.coe_smul_of_tower, smul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [smul_comm (a i) t]
  · intro k _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem lowerRank {U : Type*} [AddCommGroup U] [Module K U]
    (A B : U →ₗ[K] E) :
    ∀ᶠ t : K in cofinite, finrank K (range A) ≤ finrank K (range (A + t • B)) := by
  classical
  let basis := Module.finBasis K (range A)
  choose lift hlift using fun i => (basis i).property
  have h0 : LinearIndependent K (fun i => A (lift i) + (0:K) • B (lift i)) := by
    simp only [zero_smul, add_zero, hlift]
    exact basis.linearIndependent.map' (range A).subtype (ker_eq_bot.mpr Subtype.val_injective)
  filter_upwards [eventually_linearIndependent h0] with t ht
  let u := fun i => (⟨_, lift i,rfl⟩ : range (A + t • B))
  have hli : LinearIndependent K u := LinearIndependent.of_comp (range (A + t • B)).subtype ht
  simpa using hli.fintype_card_le_finrank
end Wild
