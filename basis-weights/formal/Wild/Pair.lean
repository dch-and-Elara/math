import Wild.Alternating
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Module LinearMap
namespace Wild
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L]

set_option maxHeartbeats 800000

variable {r : ℕ}

def form (f : L →ₗ[K] K) : LinearMap.BilinForm K L where
  toFun a := f.comp (ray K L a)
  map_add' := by
    intro a b; apply LinearMap.ext; intro c
    simp [ray, mul_add]
  map_smul' := by
    intro t b; apply LinearMap.ext; intro c
    simp [ray]

theorem orth (D : Submodule K L) :
    ∃ (f : L →ₗ[K] K) (T : Submodule K L), finrank K T + finrank K D = finrank K L ∧
      ∀ x : L, x ∈ D ↔ ∀ t ∈ T, f (t*x) = 0 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  have hs : (form f).IsSymm := by
    constructor; intro x y; exact congrArg f (mul_comm y x)
  have hn : (form f).Nondegenerate := by
    constructor
    · intro x h
      by_contra hne
      have hz : f (x⁻¹ * x) = 0 := h x⁻¹
      rw [inv_mul_cancel₀ hne, hf] at hz
      exact one_ne_zero hz
    · intro x h
      by_contra hne
      have hz : f (x * x⁻¹) = 0 := h x⁻¹
      rw [mul_inv_cancel₀ hne,hf] at hz
      exact one_ne_zero hz
  refine ⟨f,(form f).orthogonal D, ?_, fun x => ?_⟩
  · rw [LinearMap.BilinForm.finrank_orthogonal hn, Nat.sub_add_cancel D.finrank_le]
  · conv_lhs => rw [← LinearMap.BilinForm.orthogonal_orthogonal hn hs.isRefl D]
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    exact forall_congr' fun t => forall_congr' fun _ => by rw [mul_comm]; rfl

def block (V : Submodule K (Fin r → L)) (T : Submodule K L) :
    T × V →ₗ[K] (Fin (r+1) → L) where
  toFun p := Fin.cons (p.1:L) (p.2:Fin r → L)
  map_add' := by
    intro p q; funext i; cases i using Fin.cases <;> simp
  map_smul' := by
    intro a p; funext i; cases i using Fin.cases <;> simp

theorem blockRank (V : Submodule K (Fin r → L)) (T : Submodule K L) :
    finrank K (range (block V T)) = finrank K T + finrank K V := by
  have hi : Function.Injective (block V T) := by
    intro p q he
    apply Prod.ext
    · exact Subtype.ext (by simpa [block] using congrFun he 0)
    · apply Subtype.ext; funext i
      simpa [block] using congrFun he i.succ
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_prod]

theorem blockMem {V : Submodule K (Fin r → L)} {T : Submodule K L}
    {z : Fin (r+1) → L} (h : z ∈ range (block V T)) :
    z 0 ∈ T ∧ (fun i : Fin r => z i.succ) ∈ V := by
  obtain ⟨p,rfl⟩ := h
  simp [block]
end Wild
