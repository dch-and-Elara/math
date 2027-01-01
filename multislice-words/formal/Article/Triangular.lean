import Article.HookSpaces

namespace Multislice.Hook
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1460000
variable {n d : ℕ}

abbrev Pivots (n d : ℕ) := {σ : Sn n // Good d σ}

variable (R : Type) [Ring R]

theorem leading (x : Pivots n d) :
    ∃ f∈rows R n d, f x=1 ∧ ∀ σ, before σ x.val → f σ=0 := by
  obtain ⟨A,t,u⟩ := x.property
  have small : (univ \ A).card ≤ d := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin];omega
  refine ⟨_,generator R x.val small,ite_eq_left (fun _ _ => rfl),fun σ h => ?_⟩
  exact ite_eq_right fun m =>
    (Std.Irrefl.irrefl x.val) (trans (first_cylinder u m (by
      rintro e
      exact Std.Irrefl.irrefl σ (e ▸ h))) h)

theorem fill (y : Pivots n d → R) :
    ∃ f∈rows R n d, ∀ x : Pivots n d, f x.val=y x := by
  classical
  let mismatch (f : Sn n → R) : Set (Sn n) :=
    {x | ∃ h : Good d x, f x≠y ⟨x,h⟩}
  have least (f : Sn n → R) (h : (mismatch f).Nonempty) :
      ∃ x∈mismatch f, ∀ u∈mismatch f, ¬before u x :=
    ⟨_,wf.min_mem _ h,fun _ m => wf.not_lt_min _ m⟩
  by_contra! bad
  have ne (f) (h : f∈rows R n d) : (mismatch f).Nonempty := by
    obtain ⟨x,e⟩ := bad f h
    exact ⟨x.val,x.property,e⟩
  let T : Set (Sn n) := {x | ∃ f∈rows R n d, x∈mismatch f ∧ ∀ u∈mismatch f, ¬before u x}
  have ht : T.Nonempty := by
    obtain ⟨x,h,k⟩ := least 0 (ne 0 (Submodule.zero_mem _))
    exact ⟨x,0,Submodule.zero_mem _,h,k⟩
  let x := wf_reverse.min T ht
  obtain ⟨f,hf,⟨e,r⟩,l⟩ := wf_reverse.min_mem T ht
  let v : Pivots n d := ⟨x,e⟩
  obtain ⟨g,hg,k,p⟩ := leading R v
  let w := f + (y v-f x) • g
  have hw : w∈rows R n d := Submodule.add_mem _ hf (Submodule.smul_mem _ _ hg)
  obtain ⟨u,a,b⟩ := least w (ne _ hw)
  have m : u∈T := ⟨w,hw,a,b⟩
  obtain ⟨gu,failure⟩ := a
  rcases compare x u with h|h|h
  · exact wf_reverse.not_lt_min T m h
  · subst u
    apply failure
    change g x=1 at k
    change f x + (y v-f x)*g x=y v
    rw [k,mul_one,add_sub_cancel]
  apply failure
  have eq : f u = y ⟨u,gu⟩ := by
    by_contra q
    exact l u ⟨gu,q⟩ h
  simp [w,p u h,eq]

def restrict : checks R n d →ₗ[R] (Pivots n d → R) where
  toFun f x := f.val x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective : Function.Injective (restrict (n:=n) (d:=d) R) := by
  intro f g h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply determined R ((checks R n d).sub_mem f.property g.property)
  intro σ v
  exact sub_eq_zero.mpr (congrFun h ⟨σ,v⟩)

def split (n d : ℕ) : checks R n d ≃ₗ[R] (Pivots n d → R) :=
  LinearEquiv.ofBijective (restrict R) ⟨injective R,fun y => by
    obtain ⟨f,h,e⟩ := fill R y
    exact ⟨⟨f,correct R h⟩,funext e⟩⟩

theorem equality : rows R n d = checks R n d := by
  refine le_antisymm (correct R) ?_
  intro f hf
  obtain ⟨g,h,e⟩ := fill R (restrict R (⟨f,hf⟩:checks R n d))
  have eq : g=f := congrArg Subtype.val (injective R
    (a₁:=(⟨g,correct R h⟩:checks R n d)) (a₂:=⟨f,hf⟩) (funext e))
  exact eq ▸ h

theorem dimension (K : Type) [Field K] :
    Module.finrank K (rows K n d) = Fintype.card (Pivots n d) := by
  rw [equality,(split K n d).finrank_eq,Module.finrank_pi]

#print axioms equality
#print axioms split

end
end Multislice.Hook
