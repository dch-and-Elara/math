import Wild.Change
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

noncomputable section
namespace Wild.Change
open Module Polynomial
open scoped RatFunc
attribute [-instance] RatFunc.instSMulOfFractionRingPolynomial
attribute [local instance] Polynomial.algebra
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
set_option maxHeartbeats 1000000

variable {r : ℕ}

theorem bound {V : Submodule K (Fin r → L)} {D : Submodule K L} (hr : 0 < r)
    (h : ∀ z : Fin r → Fin r → L, (∀ i, z i ∈ V) → det z ∈ D)
    (hs : ∀ c : L, (∀ z : Fin r → Fin r → L, (∀ i, z i ∈ V) → c * det z ∈ D) →
      ∃ a : K, algebraMap K L a = c) :
    finrank K V + 1 ≤ finrank K D + r := by
  classical
  cases finite_or_infinite K with
  | inr hK => exact detBound hr h hs
  | inl hK =>
    let : Infinite (RatFunc K) := ratInfinite K
    let : Module.Finite (RatFunc K) (RatFunc L) := ratFinite K L
    let b := finBasis K V
    let y := fun i j => ι L ((b i).val j)
    let W := Submodule.span (RatFunc K) (Set.range y)
    have hli := rowLI (b.linearIndependent.map' V.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective))
    have hw : finrank (RatFunc K) W = finrank K V :=
      (finrank_span_eq_card hli).trans (Fintype.card_fin _)
    have hd : finrank (RatFunc K) (lifted D) ≤ finrank K D := by
      have hl := constLI ((finBasis K D).linearIndependent.map' D.subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective))
      have le : lifted D ≤ Submodule.span (RatFunc K)
          (Set.range fun i => ι L (finBasis K D i).val) :=
        fun _ hx => (Submodule.mem_span_range_iff_exists_fun _).mpr (coordinates D hx)
      exact (Submodule.finrank_mono le).trans_eq ((finrank_span_eq_card hl).trans (Fintype.card_fin _))
    have hm (v : V) : (fun j => ι L (v.val j)) ∈ W := by
      apply (Submodule.mem_span_range_iff_exists_fun _).mpr
      refine ⟨fun i => ι K (b.repr v i),?_⟩
      funext j
      have he := congrArg (fun x : V => ι L (x.val j)) (b.sum_repr v)
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        map_sum, liftScale, y] using he
    have he (z : Fin r → Fin r → L) : det (fun i j => ι L (z i j)) = ι L (det z) :=
      ((ι L).map_det (Matrix.of z)).symm
    have hl : finrank (RatFunc K) W + 1 ≤ finrank (RatFunc K) (lifted D) + r := by
      apply detBound hr
      · intro z hz
        choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun _).mp (hz i)
        let d := (Matrix.detRowAlternating (n := Fin r) (R := RatFunc L)).toMultilinearMap.restrictScalars (RatFunc K)
        change d z ∈ lifted D
        rw [← funext ha,d.map_sum_finset]
        apply Submodule.sum_mem
        intro p _
        rw [d.map_smul_univ]
        apply Submodule.smul_mem
        change det (fun i j => ι L ((b (p i)).val j)) ∈ lifted D
        rw [he]
        exact Submodule.subset_span ⟨⟨_,h _ (fun i => (b (p i)).property)⟩,rfl⟩
      · intro c hc
        apply scalarLift V D hs
        intro z hz
        rw [← he]
        exact hc _ (fun i => hm ⟨_,hz i⟩)
    omega
end Wild.Change
