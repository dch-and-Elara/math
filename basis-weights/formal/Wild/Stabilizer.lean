import Wild.Descent
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Module LinearMap
namespace Wild
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L]

set_option maxHeartbeats 800000

variable {r : ℕ}

def determinants (V : Submodule K (Fin r → L)) : Submodule K L :=
  Submodule.span K (Set.range fun z : Fin r → V => det fun i => (z i).val)

theorem stability (V : Submodule K (Fin r → L)) (hr : 0 < r) :
    let D := determinants V
    let F := scalars L D
    let W := Submodule.span F (V : Set (Fin r → L))
    finrank K (W.restrictScalars K) + finrank K F ≤ finrank K D + r * finrank K F := by
  classical
  intro D F W
  let D' := over F D (le_refl F)
  have hin (z : Fin r → Fin r → L) (hz : ∀ i, z i ∈ W) : det z ∈ D' := by
    have he : W = Submodule.span F (Set.range fun v : V => v.val) := by
      simp [W]
    simp only [he,← Finsupp.range_linearCombination,LinearMap.mem_range,
      Finsupp.linearCombination_apply,Finsupp.sum] at hz
    choose c hc using hz
    let d := (Matrix.detRowAlternating (n := Fin r) (R := L)).toMultilinearMap.restrictScalars F
    change d z ∈ D'
    rw [show z = fun i => ∑ j ∈ (c i).support, c i j • (j:Fin r → L) from
      funext fun i => (hc i).symm, d.map_sum_finset]
    refine D'.sum_mem fun p _ => ?_
    rw [d.map_smul_univ]
    apply D'.smul_mem
    exact (show det (fun i => (p i).val) ∈ D from Submodule.subset_span ⟨p,rfl⟩)
  have hs (a : L) (ha : ∀ z : Fin r → Fin r → L, (∀ i, z i ∈ W) → a * det z ∈ D') :
      ∃ c : F, algebraMap F L c = a := by
    have h : a ∈ F := by
      intro x hx
      change a * x ∈ D
      refine Submodule.span_induction (p := fun x _ => a * x ∈ D) ?_ (by simp)
        (fun x y _ _ h1 h2 => by rw [mul_add]; exact D.add_mem h1 h2)
        (fun t x _ h1 => by rw [mul_smul_comm]; exact D.smul_mem _ h1) hx
      rintro _ ⟨z,rfl⟩
      exact ha _ (fun i => Submodule.subset_span (z i).property)
    exact ⟨⟨a,h⟩,rfl⟩
  have hl := Change.bound hr hin hs
  let : Module K W := inferInstanceAs (Module K (W.restrictScalars K))
  let : IsScalarTower K F W := ⟨fun a b x => Subtype.ext (smul_assoc a b (x : Fin r → L))⟩
  let : Module K D' := inferInstanceAs (Module K D)
  let : IsScalarTower K F D' := ⟨fun a b x => Subtype.ext (smul_assoc a (b:L) (x : L))⟩
  have hle := Nat.mul_le_mul_left (finrank K F) hl
  rw [mul_add,mul_add,mul_one,finrank_mul_finrank,finrank_mul_finrank,mul_comm _ r] at hle
  exact hle
#print axioms stability
end Wild
