import Tower.NormLocal
import Mathlib.NumberTheory.NumberField.ProductFormula

open NumberField Finset
namespace Seven.Tower.Norm
noncomputable section

/-- A finite list of relevant places, containing all infinite and all
dyadic ones. The factor at a complex place is squared. -/
structure Support (K : Type) [Field K] [NumberField K] (V : Type) where
  finite : Finset (FinitePlace K)
  dyadic : ∀ v : FinitePlace K, v 2 ≠ 1 → v ∈ finite
  label : V ≃ (InfinitePlace K ⊕ ↥finite)

namespace Support
variable {K V : Type} [Field K] [NumberField K] [Fintype V] (S : Support K V)

def weight (v : V) : ℝ :=
  Sum.elim (fun w : InfinitePlace K => w 2 ^ w.mult)
    (fun w : ↥S.finite => w.val 2) (S.label v)

theorem balance : ∏ v, S.weight v = 1 := by
  have h := NumberField.prod_abs_eq_one (K := K) (show (2:K) ≠ 0 by norm_num)
  rw [finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace K => w 2)
    (s := S.finite) (fun w hw => S.dyadic w hw),
    Finset.prod_subtype (p := (· ∈ S.finite)) S.finite (fun _ => Iff.rfl)] at h
  unfold weight
  rw [Equiv.prod_comp S.label,Fintype.prod_sum_type]
  exact h

/-- The usual local volume identity is needed only for doubling on
the twist, not for the restriction of scalars isogeny. -/
def Volume (L : V → Local) : Prop :=
  ∀ v, ((twice (L v).B).range.index : ℝ) * S.weight v ^ 2 =
    Nat.card (twice (L v).B).ker

def ratio (L : Local) : ℝ := (L.q.N.range.index : ℝ) / Nat.card L.q.N.ker

theorem ratio_product (L : V → Local) (hv : S.Volume L)
    (hk : ∀ v, Finite (twice (L v).B).ker) :
    ∏ v, ratio (L v) = ((∏ v, (L v).idx : ℕ) : ℝ) := by
  have he (v) : ratio (L v) * S.weight v ^ 2 = ((L v).idx : ℝ) := by
    have hp : (Nat.card (twice (L v).B).ker : ℝ) ≠ 0 := by
      have := hk v
      exact_mod_cast (Nat.card_pos (α := (twice (L v).B).ker)).ne'
    rw [ratio,Points.norm_kernel,Points.norm_index,Nat.cast_mul,div_mul_eq_mul_div,
      div_eq_iff hp,← hv v,Local.idx]
    ring
  rw [← mul_one (∏ v, ratio (L v)),← one_pow (M := ℝ) 2,← S.balance,
    ← Finset.prod_pow,← Finset.prod_mul_distrib]
  simp_rw [he,Nat.cast_prod]

end Support
end
#print axioms Support.balance
#print axioms Support.ratio_product
end Seven.Tower.Norm
