import Article.Criterion

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

theorem integer_round {s : Finset I} {v : I→ℂ} {m : ℕ}
    (p : 0<q) (n : s.card=m*q) (r : ∀ j∈s,v j^q=1)
    (u : ∀ k : ℕ,0<k → k<q → ‖∑ i∈s,v i^k‖<1) : Uniform q m s v := by
  refine counted p r n ?_
  intro z a
  let g (j : ℕ) := (∑ i∈s,v i^j)/z^j
  let t := s.filter fun i => v i=z
  have k : ∑ j∈range q,g j=q*(t.card:ℂ) := by
    simpa only [g,t,mul_one,nsmul_eq_mul,sum_const] using invert p r a (fun _ => 1)
  have v0 : g 0=s.card := by simp [g]
  have b : ∑ j∈(range q).erase 0,(g j).re ≤ ∑ j∈(range q).erase 0,(1:ℝ) := by
    refine sum_le_sum fun j h => (Complex.re_le_norm _).trans ?_
    obtain ⟨e,d⟩ := mem_erase.mp h
    unfold g;rw [((root_unit p On.one a).pow j).quotient]
    exact (u _ (Nat.pos_of_ne_zero e) (mem_range.mp d)).le
  rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_range.mpr p),card_range,
    Nat.cast_sub p,Nat.cast_one] at b
  rw [←sum_erase_add _ _ (mem_range.mpr p),v0] at k
  have h := congrArg Complex.re k
  rw [Complex.add_re,Complex.re_sum,Complex.natCast_re] at h
  have j : ((q:ℂ)*t.card).re=(q:ℝ)*t.card := by simp
  rw [j,n,Nat.cast_mul] at h
  change t.card≤ m
  by_contra! c
  have l : (m:ℝ)+1≤t.card := by exact_mod_cast c
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) q)]

variable [Fintype I] {o : I} {H : Mat I}

theorem accurate (d : Ready q ε δ o H) {a} (l : 64*δ<‖product (H a)-1‖) :
    ∃ K z,On z ∧ Seed q 2 o K ∧ Admissible q o K (active δ H) (dark q δ (H a)) ∧
      Solution q o (twist K (active δ H) (dark q δ (H a)) z) ∧
      ‖H-twist K (active δ H) (dark q δ (H a)) z‖≤34*δ/q := by
  obtain ⟨z,u,w,_⟩ := short_root d.pos (d.torus.on a).all
  obtain ⟨K,g,b,t⟩ := d.separated l u w
  have k := t.bound (by linarith [d.dn]) d.pos
  rw [←shift_norm _ _ _ _ u,twist_mul,inv_mul_cancel₀ u.nz,twist_one] at k
  exact ⟨K,z,u,g,b,g.twisted b u,k⟩

theorem odd_recovery (d : Ready q ε δ o H) (l : Odd q) :
    ∃ K,Seed q 2 o K ∧ ‖H-K‖≤130*δ/q ∧
      ∀ i j,∀ z : ℂ,z^q=1 → z≠K i j → ‖H i j-K i j‖<‖H i j-z‖ := by
  obtain ⟨K,s,t⟩ := d.simple (d.odd_small l)
  exact ⟨K,s,t.bound (by linarith [d.dn]) d.pos,fun i j _ => t.unique d.pos (by linarith [d.ds]) i j⟩

theorem two_polygon {v : I→ℂ} (a : 0<q) (n : Fintype.card I=2*q)
    (u : UnitVec v) (e : ∃ i,v i=1) (m : Moment q 0 v) :
    (∀ i,v i^q=1 ∨ v i^q=product v) ∧
    (product v=1 → Uniform q 2 univ v) ∧
    (product v≠1 → (dark q 0 v).card=q ∧
      (∀ i∈dark q 0 v,v i^q=product v) ∧
      ∀ k : ℕ,0<k → k<q → ∑ i∈dark q 0 v,v i^k=0) := by
  have d : Pair q 0 v := ⟨a,le_rfl,n,u,e,by linarith [m.flat le_rfl zero_le_one]⟩
  have w (i) : v i^q=1 ∨ v i^q=product v := by
    simpa only [norm_le_zero_iff,sub_eq_zero] using d.near i
  refine ⟨w,fun t => integer_round a (by simpa using n) ?_ ?_,?_⟩
  · exact fun i _ => (w i).elim id (fun h => h.trans t)
  · exact fun k b l => (m k b l).trans_lt zero_lt_one
  intro h
  have p : 16*0 < ‖product v-1‖ := by rw [mul_zero];exact norm_pos_iff.mpr (sub_ne_zero.mpr h)
  refine ⟨(d.sizes p).1,fun i k => sub_eq_zero.mp (norm_le_zero_iff.mp (d.far k)),?_⟩
  intro k b l
  have z := d.restricted (add_comm _ _) u.all On.one p (fun _ hi => d.far hi) (d.sizes p).1 b l
  rw [mul_zero,norm_le_zero_iff] at z
  exact z

end
end PhasePowers
