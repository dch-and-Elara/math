import Article.Kernels

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {X Y : Vel I} {j l : I}

def Pass (q : ℕ) (o : I) (K : Mat I) :=
  count K=1 ∨ (count K=2 ∧ ∃ R S,Admissible q o K R S)
def AllPass (q : ℕ) (o : I) := ∀ K,Seed q 2 o K → Pass q o K

def Integrable (q : ℕ) (o : I) (H : Mat I) :=
  ∀ X∈directions q o H, Solution q o (step H X)

theorem integrate (a : 2≤q) (n : Fintype.card I=2*q) (b : Solution q o H)
    (k : Seed q 2 o H → Pass q o H) : Integrable q o H := by
  have p : 0<q := by omega
  intro X x
  by_cases e : Seed q 2 o H
  · have y := formula e p n
    rcases k e with r|⟨r,R,S,d⟩
    · have m : directions q o H=⊥ := Submodule.finrank_eq_zero.mp (by omega)
      rw [m,Submodule.mem_bot] at x
      rwa [x,step_zero]
    have t : Submodule.span ℝ {mask R S}=directions q o H := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mask_in e d (base_mem _ _ _)))
      rw [finrank_span_singleton (mask_ne d.1 p)];omega
    rw [←t] at x
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp x
    exact orbit_line e d (base_mem _ _ _) c
  obtain ⟨K,R,S,h,t,z,u,rfl⟩ := ((classification a n).mp b).resolve_left e
  have w := mt (h.point p n t u).mpr e
  rw [off_seed p n h t u w] at x
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp x
  exact orbit_line h t ⟨z,u,rfl⟩ c

theorem transverse (q : ℕ) (o : I) (H : Mat I) :
    ∃ (P : Vel I →ₗ[ℝ] Vel I) (C : ℝ),0<C ∧ (∀ X,P X∈directions q o H) ∧
      ∀ X,Flat o X → ‖X-P X‖≤C*‖linear q H (X-P X)‖ := by
  let T := directions q o H
  obtain ⟨U,h⟩ := T.exists_isCompl
  let P := T.projection U h
  let V := flatSpace o ⊓ (LinearMap.ker P)
  let L := (linear q H).toLinearMap.comp V.subtype
  have k : Function.Injective L := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro m z
    have u : m.val∈T := ⟨m.property.1,z⟩
    have a : P m.val=m.val := Submodule.projection_apply_left h ⟨_,u⟩
    exact Subtype.ext (a.symm.trans (LinearMap.mem_ker.mp m.property.2))
  obtain ⟨c,p,r⟩ := L.injective_iff_antilipschitz.mp k
  have m : ∀ X,P X∈T := fun _ => Submodule.projection_apply_mem _ _
  refine ⟨P,c,by exact_mod_cast p,m,?_⟩
  intro X t
  have b : X-P X∈V := by
    refine ⟨(flatSpace o).sub_mem t (m X).1,?_⟩
    change P (X-P X)=0
    rw [map_sub,sub_eq_zero]
    exact (Submodule.projection_apply_left h ⟨_,m X⟩).symm
  have d := r.le_mul_dist ⟨X-P X,b⟩ 0
  rw [map_zero,dist_zero_right,dist_zero_right] at d
  exact d

end
end PhasePowers
