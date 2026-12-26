import SS3.Finish

/-! Public forms using the actual ground set and subtraction in the integers. -/
namespace SS3
open Set Journal.Weights
variable {G E : Type*} [AddCommGroup G] [Finite G] [Finite E]

private theorem cast_bound (h r m n : ℕ) (hb : h * (1+m) ≤ n + h*r) :
    (h : ℤ) * (1 - (r : ℤ) + (m : ℤ)) ≤ (n : ℤ) := by
  have he : (h : ℤ) * (1 + (m : ℤ)) ≤ (n : ℤ) + (h : ℤ) * (r : ℤ) := by
    exact_mod_cast hb
  rw [sub_add_eq_add_sub, mul_sub]
  exact sub_le_iff_le_add.mpr he

/-- The list theorem. The rank sum is over the actual quotient, with each
ground element included whenever one of its weights maps to that coset. -/
theorem list_weight_bound (M : Matroid E) (W : E → Set G) (hr : M.eRank.toNat ≤ 3) :
    let S := sums M W
    let H := periods S
    let A := fun q : G ⧸ H => {e ∈ M.E | ∃ g ∈ W e, QuotientAddGroup.mk' H g = q}
    (Nat.card H : ℤ) * (1 - (M.eRank.toNat : ℤ) +
      ((∑ᶠ q : G ⧸ H, (M.eRk (A q)).toNat : ℕ) : ℤ)) ≤ (S.ncard : ℤ) := by
  intro S H A
  have hm : (∑ᶠ q : G ⧸ H, (M.eRk (A q)).toNat) =
      mass M (project (periodQuotient S) W) := by
    unfold mass
    apply finsum_congr
    intro q
    have ha : A q = fibre (project (periodQuotient S) W) q ∩ M.E := by
      ext e
      exact and_comm
    rw [ha,M.eRk_inter_ground]
    rfl
  rw [hm]
  exact cast_bound _ _ _ _ (schrijverSeymour_rank_le_three M W hr)

def basisSums (M : Matroid E) (w : E → G) : Set G :=
  {s | ∃ B : Finset E, M.IsBase (B : Set E) ∧ ∑ e ∈ B, w e = s}

omit [Finite E] [Finite G] in
theorem sums_singletons (M : Matroid E) (w : E → G) :
    sums M (fun e => {w e}) = basisSums M w := by
  ext s
  constructor
  · rintro ⟨B,hB,f,hf,rfl⟩
    exact ⟨B,hB,Finset.sum_congr rfl fun i hi => (mem_singleton_iff.mp (hf i hi)).symm⟩
  · rintro ⟨B,hB,rfl⟩
    exact ⟨B,hB,w,fun i _ => mem_singleton _,rfl⟩

/-- The ordinary Schrijver–Seymour inequality for a single weight on each element. -/
theorem singleton_weight_bound (M : Matroid E) (w : E → G) (hr : M.eRank.toNat ≤ 3) :
    let S := basisSums M w
    let H := periods S
    let A := fun q : G ⧸ H => {e ∈ M.E | QuotientAddGroup.mk' H (w e) = q}
    (Nat.card H : ℤ) * (1 - (M.eRank.toNat : ℤ) +
      ((∑ᶠ q : G ⧸ H, (M.eRk (A q)).toNat : ℕ) : ℤ)) ≤ (S.ncard : ℤ) := by
  rw [← sums_singletons M w]
  simpa only [Set.mem_singleton_iff, exists_eq_left] using
    list_weight_bound M (fun e => {w e}) hr

end SS3
