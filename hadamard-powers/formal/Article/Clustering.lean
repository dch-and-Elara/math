import Article.Energy

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {v : I→ℂ}

theorem cluster {s : Finset I} (u : UnitVec v) (m : Moment q ε v) (c : On b)
    (a : 0<q) (p : 0≤ε) (e : ε≤1/100)
    {d : ℕ} (n : Fintype.card I=d*q) (w : d≤2)
    (t : ∀ i∈s,q*‖v i-b‖ ≤ 1/3) : s.card ≤ d := by
  have z := energy u m p c
  have g := sum_le_sum_of_subset_of_nonneg (f:=fun i => ‖wave q b (v i)‖^2)
    (subset_univ s) (fun i _ _ => sq_nonneg _)
  have k := sum_le_sum (s:=s) (fun i hi =>
    pow_le_pow_left₀ (by positivity) (peak (u i) c (t i hi)) 2)
  rw [sum_const,nsmul_eq_mul] at k
  rw [n,Nat.cast_mul] at z
  by_contra! h
  have f : (d:ℝ)+1 ≤ s.card := by exact_mod_cast h
  have r := (mul_le_mul_of_nonneg_right f (sq_nonneg _)).trans (k.trans (g.trans z))
  have v : ((d:ℝ)+1)*(5/6)^2 ≤ ε+d := by
    apply le_of_mul_le_mul_right _ (show 0<(q:ℝ)^2 by positivity)
    linarith
  have b : (d:ℝ)≤2 := by exact_mod_cast w
  linarith

theorem rounded {x : I→ℂ} (u : UnitVec v) (m : Moment q ε v)
    (a : 0<q) (p : 0≤ε) (e : ε≤1/100)
    {d : ℕ} (n : Fintype.card I=d*q) (w : d≤2)
    (h : ∀ i,x i^q=1) (t : ∀ i,q*‖v i-x i‖ ≤ 1/3) :
    Uniform q d univ x := by
  apply counted a (fun i _ => h i) (by simpa using n)
  intro b hb
  apply cluster u m (root_unit a On.one hb) a p e n w
  intro i hi
  rw [←(mem_filter.mp hi).2]
  exact t i

theorem double_disk (u : UnitVec v) (m : Moment q ε v)
    (a : 0<q) (p : 0≤ε) (e : ε≤1/100) (n : Fintype.card I=2*q)
    (t : ∀ i,‖v i^q-1‖ ≤ 1/10) {b : ℂ} (h : b^q=1) :
    (univ.filter fun i => (q:ℝ)*‖v i-b‖ < 1/4).card=2 := by
  choose x r s using fun i => nearest a (u i) On.one
  have k (i) : q*‖v i-x i‖ < 1/4 := by linarith [s i,t i]
  have j := rounded u m a p e n le_rfl r (fun i => by linarith [k i])
  have d : (univ.filter fun i => (q:ℝ)*‖v i-b‖ < 1/4) = univ.filter (fun i => x i=b) := by
    refine filter_congr fun i _ => ⟨?_,?_⟩
    · intro c
      by_contra vne
      have l := spacing a (root_unit a On.one (r i)) (root_unit a On.one h)
        ((r i).trans h.symm) vne
      have f := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (x i) (v i) b)
        (Nat.cast_nonneg (α:=ℝ) q)
      rw [norm_sub_rev (x i) (v i)] at f
      linarith [k i]
    intro m;rw [←m];exact k i
  rw [d];exact j.2 _ h

end
end PhasePowers
