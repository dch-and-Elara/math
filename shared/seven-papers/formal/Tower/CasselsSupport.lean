import Tower.NormProduct

open NumberField
namespace Seven.Tower.Norm
noncomputable section

variable {K : Type} [Field K] [NumberField K]

abbrev SitesOf (K : Type) [Field K] [NumberField K] := InfinitePlace K ⊕ FinitePlace K

def localTwo : SitesOf K → ℝ :=
  Sum.elim (fun w => w 2 ^ w.mult) (fun w => w 2)

def total (L : SitesOf K → Local) : ℝ :=
  (∏ w : InfinitePlace K, Support.ratio (L (.inl w))) *
    ∏ᶠ w : FinitePlace K, Support.ratio (L (.inr w))

structure VolumeLaw (L : SitesOf K → Local) : Prop where
  torsion : ∀ v, Finite (twice (L v).B).ker
  jacobian : ∀ v, ((twice (L v).B).range.index : ℝ) * (localTwo v)^2 =
    Nat.card (twice (L v).B).ker
  support : Function.HasFiniteMulSupport (fun w : FinitePlace K => Support.ratio (L (.inr w)))

namespace Support
variable {V : Type} [Fintype V] (S : Support K V)

def place (v : V) : SitesOf K := Sum.map id Subtype.val (S.label v)

theorem formula (L : SitesOf K → Local) (h : VolumeLaw L) (T : Finset (FinitePlace K)) :
    ∃ (V : Type) (_ : Fintype V) (S : Support K V),
      T ⊆ S.finite ∧ S.Volume (L ∘ S.place) ∧
      (∏ i, ratio (L (S.place i))) = total L := by
  classical
  have h₂ : Set.Finite (Function.mulSupport (fun w : FinitePlace K => w 2)) :=
    FinitePlace.hasFiniteMulSupport (show (2:K) ≠ 0 by norm_num)
  have h₀ : Set.Finite (Function.mulSupport
      (fun w : FinitePlace K => ratio (L (.inr w)))) := h.support
  let t := T ∪ h₂.toFinset ∪ h₀.toFinset
  let W := InfinitePlace K ⊕ ↥t
  let R : Support K W := ⟨t,fun v hv => Finset.mem_union_left _
    (Finset.mem_union_right _ (h₂.mem_toFinset.mpr hv)),Equiv.refl _⟩
  refine ⟨W,inferInstance,R,?_,?_,?_⟩
  · exact fun _ hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  · intro v
    cases v with
    | inl w => exact h.jacobian (.inl w)
    | inr w => exact h.jacobian (.inr w.val)
  · rw [total,finprod_eq_prod_of_mulSupport_subset _ (s:=t)
        (fun _ hw => Finset.mem_union_right _ (h₀.mem_toFinset.mpr hw)),
      Finset.prod_subtype (p := (· ∈ t)) t (fun _ => Iff.rfl)]
    exact Fintype.prod_sum_type (fun i : W => ratio (L (R.place i)))

end Support
end
#print axioms Support.formula
end Seven.Tower.Norm
