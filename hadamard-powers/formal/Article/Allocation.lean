import Article.Separated

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {v : I→ℂ}

namespace Pair
variable (d : Pair q δ v) {s : Finset I} {t r : ℂ}
include d

theorem assign (e : t+r=1+product v) (ut : On t) (ur : On r)
    (a : 16*δ < ‖t-r‖) (k : ∀ i∈s,‖v i^q-t‖≤δ) (m : s.card=q)
    {f : I→ℂ} (h : ∀ i∈s,f i^q=1) {x : ℂ}
    (c : ∀ i∈s,q*‖v i-x*f i‖ ≤ 1/4) : Uniform q 1 s f := by
  have u := d.inject e ut ur a k c
  refine counted d.pos h (by simp [m]) ?_
  intro z _
  rw [card_le_one]
  intro i hi j hj
  obtain ⟨b,p⟩ := mem_filter.mp hi
  obtain ⟨g,q⟩ := mem_filter.mp hj
  exact u b g (by simp only [p,q])

theorem allocate (e : t+r=1+product v) (ut : On t) (ur : On r)
    (a : 16*δ < ‖t-r‖) (k : ∀ i∈s,‖v i^q-t‖≤δ) (m : s.card=q) :
    ∃ (x : ℂ) (f : I→ℂ),On x ∧ x^q=t ∧ Uniform q 1 s f ∧
      ∀ i∈s,q*‖v i-x*f i‖≤2*δ := by
  obtain ⟨x,b,w,_⟩ := short_root d.pos ut
  choose g p l using fun i => nearest d.pos (d.unit i) ut
  let f := fun i => g i/x
  have j (i) (hi : i∈s) : q*‖v i-x*f i‖≤2*δ := by
    rw [show x*f i=g i from mul_div_cancel₀ _ b.nz]
    linarith [l i,k i hi]
  refine ⟨x,f,b,w,d.assign e ut ur a k m ?_ (x:=x)
    (fun i hi => by linarith [j i hi,ut.range ur]),j⟩
  intro i _
  unfold f
  rw [div_pow,p,w,div_self ut.nz]

theorem restricted (e : t+r=1+product v) (ut : On t) (ur : On r)
    (a : 16*δ < ‖t-r‖) (k : ∀ i∈s,‖v i^q-t‖≤δ) (m : s.card=q)
    {j} (p : 0<j) (b : j<q) : ‖∑ i∈s,v i^j‖≤2*j*δ := by
  obtain ⟨x,f,c,w,g,h⟩ := d.allocate e ut ur a k m
  have z : ∑ i∈s,(x*f i)^j=0 := by
    simp only [mul_pow,←Finset.mul_sum,g.vanish p b,mul_zero]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<q from by exact_mod_cast d.pos)
  have u : ∑ i∈s,q*‖v i^j-(x*f i)^j‖ ≤ ∑ _i∈s,2*(j:ℝ)*δ := by
    apply sum_le_sum
    intro i hi
    have y := c.mul (root_unit d.pos On.one (g.1 i hi))
    have l := mul_le_mul_of_nonneg_left ((d.unit i).diff y j) (Nat.cast_nonneg (α:=ℝ) q)
    linarith [mul_le_mul_of_nonneg_left (h i hi) (Nat.cast_nonneg (α:=ℝ) j)]
  rw [←Finset.mul_sum,sum_const,nsmul_eq_mul,m] at u
  have l := norm_sum_le s (fun i => v i^j-(x*f i)^j)
  rw [sum_sub_distrib,z,sub_zero] at l
  exact (mul_le_mul_of_nonneg_left l (by positivity)).trans u
end Pair

end
end PhasePowers
