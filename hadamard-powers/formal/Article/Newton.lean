import Article.Unit

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {v : I→ℂ}

def es (v : I→ℂ) (n : ℕ) := ∑ s∈powersetCard n (univ : Finset I), ∏ i∈s,v i
def coef (v : I→ℂ) (n : ℕ) := (-1:ℂ)^n * es v n

@[simp] theorem es_zero (v : I→ℂ) : es v 0=1 := by simp [es]
@[simp] theorem coef_zero (v : I→ℂ) : coef v 0=1 := by simp [coef]

theorem es_last (v : I→ℂ) : es v (Fintype.card I) = product v := by
  unfold es product
  rw [←card_univ,powersetCard_self,sum_singleton]

theorem es_sym (u : UnitVec v) {n : ℕ} (a : n ≤ Fintype.card I) :
    es v (Fintype.card I-n) = product v * conj (es v n) := by
  unfold es
  rw [map_sum,Finset.mul_sum]
  symm
  refine sum_bij' (fun s _ => univ \ s) (fun s _ => univ \ s) ?_ ?_ ?_ ?_ ?_
  · intro s h
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_sdiff_of_subset (subset_univ _),card_univ,(mem_powersetCard.mp h).2]⟩
  · intro s h
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    rw [card_sdiff_of_subset (subset_univ _),card_univ,(mem_powersetCard.mp h).2];omega
  · intro s _;ext;simp
  · intro s _;ext;simp
  intro s _
  rw [(u.prod s).star,←div_eq_mul_inv,div_eq_iff (u.prod s).nz,prod_sdiff (subset_univ _)]
  rfl

@[simp] theorem norm_coef (v : I→ℂ) (n : ℕ) : ‖coef v n‖=‖es v n‖ := by
  simp [coef]

theorem complementary (u : UnitVec v) {n} (h : n≤Fintype.card I) :
    ‖coef v (Fintype.card I-n)‖ = ‖coef v n‖ := by
  rw [norm_coef,norm_coef,es_sym u h,u.all.scale,Complex.norm_conj]

theorem newton (v : I→ℂ) (k : ℕ) :
    k * es v k = (-1:ℂ)^(k+1) * ∑ j∈range k,coef v j * (∑ i,v i^(k-j)) := by
  have d := congrArg (MvPolynomial.aeval v) (MvPolynomial.mul_esymm_eq_sum I ℂ k)
  simp only [MvPolynomial.esymm,MvPolynomial.psum,map_mul,map_pow,map_neg,map_one,
    map_natCast,map_sum,map_prod,MvPolynomial.aeval_X] at d
  unfold coef es
  rw [d]
  congr 1
  apply sum_bij' (fun p _ => p.1) (fun j _ => (j,k-j))
  · intro i h; exact mem_range.mpr (mem_filter.mp h).2
  · intro j hj
    have h := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_antidiagonal.mpr (Nat.add_sub_of_le h.le),h⟩
  · rintro ⟨i,j⟩ h
    have z : i+j=k := mem_antidiagonal.mp (mem_filter.mp h).1
    simp [←z]
  · intro j _;rfl
  rintro ⟨i,j⟩ h
  have z : i+j=k := mem_antidiagonal.mp (mem_filter.mp h).1
  simp [←z]

theorem Moment.recursion (m : Moment q ε v) {k : ℕ} (a : k<q) :
    k * ‖coef v k‖ ≤ ε * ∑ j∈range k,‖coef v j‖ := by
  rw [norm_coef,←Complex.norm_natCast k,←norm_mul,newton]
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  have i := mem_range.mp hj
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (m _ (by omega) (by omega)) (norm_nonneg _)

end
end PhasePowers
