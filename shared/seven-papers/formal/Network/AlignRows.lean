import Network.AlignRing

noncomputable section
namespace Network.Align
open Finset Submodule
open scoped Classical
variable {V R : Type} [Fintype V] [Ring R] {S : SideGraph V}
    {α : V → ℝ} {β : ℝ} {D : Dimension Rᵐᵒᵖ R}

/-- Mutually orthogonal coordinate idempotents and a broadcast into a
    specified corner. Recovery is a ring identity on all independent inputs. -/
structure Rows (D : Dimension Rᵐᵒᵖ R) (S : SideGraph V) (α : V → ℝ) (β : ℝ) where
  E : V → R
  Q : R
  F : R
  idemp : ∀ v, E v * E v = E v
  orth : ∀ i j, i ≠ j → E i * E j = 0
  wire : Q * Q = Q
  source_trace : ∀ v, D.dim (ideal (E v)) = α v
  wire_trace : D.dim (ideal Q) = β
  domain_eq : F * (∑ i, E i) = F
  range_eq : Q * F = F
  decode : ∀ v, ∃ y z : R, E v = y*F + ∑ i ∈ S v, z*E i

def row (x : R) : Submodule R R := Submodule.span R {x}
theorem Rows.containment (r : Rows D S α β) (v : V) :
    row (r.E v) ≤ row r.F ⊔ (S v).sup (fun j => row (r.E j)) := by
  rw [row,Submodule.span_le,Set.singleton_subset_iff]
  obtain ⟨y,z,h⟩ := r.decode v
  rw [h]
  apply Submodule.add_mem
  · exact mem_sup_left (Submodule.mem_span_singleton.mpr ⟨y,rfl⟩)
  · apply mem_sup_right
    apply Submodule.sum_mem
    intro i hi
    exact (le_sup (f := fun j => row (r.E j)) hi)
      (Submodule.mem_span_singleton.mpr ⟨z,rfl⟩)

theorem Rows.independent (r : Rows D S α β) (v : V) :
    Disjoint (row (r.E v)) ((univ.filter (· ≠ v)).sup (fun i => row (r.E i))) := by
  let f : R →ₗ[R] R := LinearMap.mulRight R (r.E v)
  have hk : (univ.filter (· ≠ v)).sup (fun i => row (r.E i)) ≤ f.ker := by
    refine Finset.sup_le fun i hi => ?_
    rw [row,Submodule.span_le,Set.singleton_subset_iff]
    exact r.orth i v (mem_filter.mp hi).2
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hz : a*r.E v*r.E v = 0 := hk hy
  rwa [mul_assoc,r.idemp] at hz

theorem Rows.images [DecidableEq V] (r : Rows D S α β) (hself : ∀ i, i ∉ S i)
    {d : ℝ} (hd : ∀ i, d ≤ α i) : Nonempty (Diagram D S d (ideal r.Q)) := by
  choose y z h using r.decode
  have act (i j) (hj : j ∉ S i) : y i * r.F * r.E j = r.E i * r.E j := by
    have he := congrArg (fun x => x * r.E j) (h i)
    rw [add_mul,Finset.sum_mul, Finset.sum_eq_zero,add_zero] at he
    · exact he.symm
    · intro k hk
      rw [mul_assoc,r.orth k j (by rintro rfl; contradiction),mul_zero]
  let H (i : V) := (ideal (r.E i)).map (left r.F)
  have inv (i : V) (x : R) (hx : x ∈ ideal (r.E i)) : y i * (r.F*x) = x := by
    obtain ⟨w,rfl⟩ := (mem_ideal _ _).mp hx
    rw [← mul_assoc,← mul_assoc,act i i (hself i),r.idemp]
  refine ⟨⟨H,fun i => ?_,fun i => (fg_ideal _).map _,fun i => ?_,fun i => ?_⟩⟩
  · rintro _ ⟨x,_,rfl⟩
    exact (mem_ideal _ _).mpr ⟨r.F*x,by rw [← mul_assoc,r.range_eq]; rfl⟩
  · have he := hd i
    rw [← r.source_trace] at he
    let l : ideal (r.E i) →ₗ[Rᵐᵒᵖ] H i :=
      ((left r.F).comp (ideal (r.E i)).subtype).codRestrict (H i)
        (fun x => ⟨x.val,x.property,rfl⟩)
    apply he.trans (D.embed _ _ l ?_)
    intro x w hw
    have he' : r.F*x.val = r.F*w.val := congrArg Subtype.val hw
    exact Subtype.ext ((inv i _ x.property).symm.trans
      ((congrArg (fun a => y i * a) he').trans (inv i _ w.property)))
  · have hk : (interference S i).sup H ≤ (left (y i)).ker := by
      refine Finset.sup_le fun j hj => ?_
      have hh : j ≠ i ∧ j ∉ S i := by simpa [interference] using hj
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨w,rfl⟩ := (mem_ideal _ _).mp hx
      change y i * (r.F * (r.E j * w)) = 0
      rw [← mul_assoc,← mul_assoc,act i j hh.2,r.orth i j hh.1.symm,zero_mul]
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,hx,rfl⟩ hmem
    have hz : y i * (r.F*x) = 0 := hk hmem
    rw [inv i x hx] at hz
    rw [hz,map_zero]

#print axioms Rows.images
#print axioms Rows.containment
end Network.Align