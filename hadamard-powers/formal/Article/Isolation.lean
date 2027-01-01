import Article.Components

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {v : I→ℂ}

def Vanish (q : ℕ) (v : I→ℂ) (f : I→ℝ) :=
  ∀ k : ℕ,0<k → k<q → ∑ i,v i^k*(f i:ℂ)=0

theorem separate {s : Finset I} {x y : ℂ} (a : UnitVec v) (m : x≠y)
    (u : ∀ i∈s,v i^q=x) (w : ∀ i,i∉s → v i^q=y)
    {f : I→ℝ} (d : Vanish q v f) {k} (p : 0<k) (b : k<q) :
    ∑ i∈s,v i^k*(f i:ℂ)=0 := by
  let g (i) := v i^k*(f i:ℂ)
  have h : (∑ i,g i/v i^q)=0 := by
    have t := congrArg (starRingEnd ℂ) (d (q-k) (by omega) (by omega))
    rw [map_sum,map_zero] at t
    refine Eq.trans (sum_congr rfl fun i _ => ?_) t
    rw [map_mul,Complex.conj_ofReal,((a i).pow _).star,
      pow_sub₀ _ (a i).nz b.le,mul_inv_rev,inv_inv]
    unfold g;ring
  have z (i) : g i/v i^q = g i/y + if i∈s then g i*(x⁻¹-y⁻¹) else 0 := by
    split
    next k => rw [u i k];ring
    next k => rw [w i k,add_zero]
  have r : ∑ i,g i=0 := d k p b
  simp only [z,sum_add_distrib,←Finset.sum_div,r,zero_div,zero_add,
    ←sum_filter,filter_mem_eq_inter,univ_inter,←sum_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (by simpa using m))

omit [Fintype I] in
theorem uniform_weight {s : Finset I} (a : 0<q) (t : ∀ i∈s,v i^q=1)
    {f : I→ℝ} (d : ∀ k : ℕ,0<k → k<q → ∑ i∈s,v i^k*(f i:ℂ)=0)
    (h : b^q=1) :
    (∑ i∈s,f i)=(q:ℝ)*∑ i∈s with v i=b,f i := by
  have m := invert a t h (fun i => (f i:ℂ))
  rw [sum_eq_single_of_mem 0 (mem_range.mpr a) (by
    intro j hj k; rw [d j (by omega) (mem_range.mp hj),zero_div])] at m
  simp only [pow_zero,one_mul,div_one] at m
  exact_mod_cast m

omit [Fintype I] in
theorem single_weight {s : Finset I} (a : 0<q) (u : UnitVec v)
    (t : ∀ i∈s,v i^q=b) (n : s.card=q)
    (d : ∀ k : ℕ,0<k → k<q → ∑ i∈s,v i^k=0) {f : I→ℝ}
    (g : ∀ k : ℕ,0<k → k<q → ∑ i∈s,v i^k*(f i:ℂ)=0) :
    ∀ i∈s,(∑ j∈s,f j)=(q:ℝ)*f i := by
  intro i h
  let y (j) := v j/v i
  have k (j) (hj : j∈s) : y j^q=1 := by
    rw [show y j=v j/v i from rfl,div_pow,t _ hj,←t i h,div_self (u i |>.pow q).nz]
  have r : ∀ l : ℕ,0<l → l<q → ∑ j∈s,y j^l*((1:ℝ):ℂ)=0 := by
    intro l p w
    simp only [y,div_pow,Complex.ofReal_one,mul_one,←Finset.sum_div,d l p w,zero_div]
  have c := uniform_weight a k r (k i h)
  simp only [sum_const,nsmul_eq_mul,mul_one,n] at c
  have m : (s.filter fun j => y j=y i).card=1 := by
    have l := mul_left_cancel₀ (by positivity : (q:ℝ)≠0) ((mul_one _).trans c)
    exact_mod_cast l.symm
  have b' : s.filter (fun j => y j=y i) = {i} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (show i∈s.filter (fun j => y j=y i) from mem_filter.mpr ⟨h,rfl⟩)) (by simp [m])).symm
  have t := uniform_weight a k (f:=f) (by
    intro l p w
    simp only [y,div_pow,div_mul_eq_mul_div,←Finset.sum_div,g l p w,zero_div]) (k i h)
  rwa [b',sum_singleton] at t

end
end PhasePowers
