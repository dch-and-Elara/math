import Article.Count

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

def rephase (H : Mat I) (r c : I→ℂ) := fun i j => r i * H i j * c j

theorem rephase_rows (h : Rows q H) {r c} (u : UnitVec c) :
    Rows q (rephase H r c) := by
  intro i j d k b t
  have s (l : I) :
      quot (rephase H r c i) (rephase H r c j) l=(r i/r j)*quot (H i) (H j) l := by
    rw [quot,rephase,rephase,mul_div_mul_right _ _ (u l).nz,quot,mul_div_mul_comm]
  simp only [sums,s,mul_pow,←Finset.mul_sum,show ∑ l,quot (H i) (H j) l^k=0 from h _ _ d k b t,
    mul_zero]

omit [Fintype I] in
theorem rephase_unit (t : Cells H) {r c} (u : UnitVec r) (v : UnitVec c) :
    Cells (rephase H r c) := fun i j => ((u i).mul (t i j)).mul (v j)

theorem ungauged (o : I) :
    Cells H ∧ Rows q H ↔ ∃ K r c,Solution q o K ∧ UnitVec r ∧ UnitVec c ∧ H=rephase K r c := by
  constructor
  · rintro ⟨t,a⟩
    let r := fun i => (H i o)⁻¹
    let c := fun j => H o o/H o j
    have u : UnitVec r := fun i => (t i o).inv
    have v : UnitVec c := fun j => (t o o).div (t o j)
    refine ⟨rephase H r c,fun i => (r i)⁻¹,fun j => (c j)⁻¹,
      ⟨⟨rephase_unit t u v,?_,?_⟩,rephase_rows a v⟩,fun i => (u i).inv,fun j => (v j).inv,?_⟩
    · intro j;unfold rephase r c;field_simp [(t o o).nz,(t o j).nz]
    · intro i;unfold rephase r c;field_simp [(t o o).nz,(t i o).nz]
    ext i j : 2;unfold rephase;field_simp [(u i).nz,(v j).nz]
  rintro ⟨K,r,c,k,u,v,rfl⟩
  exact ⟨rephase_unit k.1.on u v,rephase_rows k.2 v⟩

theorem rectangle_limit (q : ℕ) (o : I) (K : Mat I) :
    {m : Finset I × Finset I | Admissible q o K m.1 m.2}.ncard ≤
      (Nat.choose (Fintype.card I-1) q)^2 := by
  let C := powersetCard q ((univ : Finset I).erase o)
  let S := {m : Finset I × Finset I | Admissible q o K m.1 m.2}
  have t (x : Finset I) (e : o∉x) (a : x.card=q) : x∈C :=
    mem_powersetCard.mpr ⟨fun j hj => mem_erase.mpr
      ⟨by rintro rfl;exact e hj,mem_univ _⟩,a⟩
  have d : (Set.toFinite S).toFinset ⊆ C ×ˢ C := by
    intro v hv
    have h := ((Set.toFinite S).mem_toFinset.mp hv).1
    exact mem_product.mpr ⟨t _ h.first h.Rsize,t _ h.initial h.Ssize⟩
  rw [Set.ncard_eq_toFinset_card S (Set.toFinite S)]
  simpa [C,card_erase_of_mem,sq] using card_le_card d

end
end PhasePowers
