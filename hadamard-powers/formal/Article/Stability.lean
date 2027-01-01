import Article.Constants

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

theorem diameter (t : Torus o H) (n : (locus q o).Nonempty) : distance q o H ≤2 := by
  obtain ⟨K,k⟩ := n
  exact (distance_le k _).trans (Solutions_near t k.1)

theorem distance_nn (q : ℕ) (o : I) (H : Mat I) : 0≤distance q o H := Metric.infDist_nonneg

theorem Ready.squared (d : Ready q ε δ o H) :
    distance q o H ^ 2 ≤ 16900 * δ^2 / (q:ℝ)^2 := by
  obtain ⟨_,a,b⟩ := d.recover
  exact (pow_le_pow_left₀ (distance_nn _ _ _) ((distance_le a H).trans b) 2).trans_eq
    (by rw [div_pow,mul_pow];norm_num)

theorem harmonic_estimate (a : 2≤q) (n : Fintype.card I=2*q) (t : Torus o H)
    (b : hq q*residual q H < 1/1000000000) :
    ∃ B, Solution q o B ∧ ‖H-B‖ ≤ 130*radius q (residual q H)/q ∧
      130*radius q (residual q H)/q ≤ 260*Real.sqrt (2*hq q*residual q H)/q := by
  obtain ⟨B,h,v⟩ := (harmonic_ready a n t b).recover
  exact ⟨B,h,v,div_le_div_of_nonneg_right (by linarith [(radius_le a (nonneg q H) b).1])
    (by positivity)⟩

theorem harmonic_global (a : 2≤q) (n : Fintype.card I=2*q) (t : Torus o H)
    (h : (locus q o).Nonempty) : distance q o H ^2 ≤ 4000000000*hq q*residual q H := by
  have w := nonneg q H
  have z := hq_ge a
  have y : 0 ≤ hq q * residual q H := mul_nonneg (by linarith) w
  by_cases b : hq q*residual q H < 1/1000000000
  · obtain ⟨B,u,k,j⟩ := harmonic_estimate a n t b
    have p : (1:ℝ) ≤ q := by exact_mod_cast (show 1≤q by omega)
    have m := ((distance_le u H).trans k).trans (j.trans
      (div_le_self (by positivity) p))
    have d := pow_le_pow_left₀ (distance_nn _ _ _) m 2
    rw [mul_pow,Real.sq_sqrt (by linarith)] at d
    linarith
  nlinarith [diameter t h,distance_nn q o H]

theorem empty_harmonic (a : 2≤q) (n : Fintype.card I=2*q) (t : Torus o H)
    (h : locus q o=∅) : 1/1000000000/hq q ≤ residual q H := by
  rw [div_le_iff₀ (by linarith [hq_ge a]),mul_comm]
  by_contra! b
  obtain ⟨B,u,_⟩ := harmonic_estimate a n t b
  exact Set.notMem_empty B (h ▸ (show B∈locus q o from u))

theorem original_global (a : 2≤q) (n : Fintype.card I=2*q) (t : Torus o H)
    (h : (locus q o).Nonempty) :
    distance q o H ^2 ≤ 64000000*(q:ℝ)^2*(q-1)*residual q H := by
  have p : (2:ℝ)≤q := by exact_mod_cast a
  have z : 0<(q:ℝ)-1 := by linarith
  have y := mul_nonneg z.le (nonneg q H)
  by_cases b : residual q H < eta q
  · have w := (regular_ready a n t b).squared
    rw [delta,mul_pow,Real.sq_sqrt y] at w
    have i : (1:ℝ) ≤ (q:ℝ)^2 := by nlinarith
    have k := w.trans (div_le_self (by positivity) i)
    linarith [mul_le_mul_of_nonneg_right i y]
  have r := (div_le_iff₀ (show 0<16000000*(q:ℝ)^2*(q-1) by positivity)).mp (le_of_not_gt b)
  nlinarith [diameter t h,distance_nn q o H]

theorem empty_original (a : 2≤q) (n : Fintype.card I=2*q) (t : Torus o H)
    (h : locus q o=∅) : eta q ≤ residual q H := by
  by_contra! b
  obtain ⟨B,u,_⟩ := (regular_ready a n t b).recover
  exact Set.notMem_empty B (h ▸ (show B∈locus q o from u))
#print axioms harmonic_global
#print axioms original_global

end
end PhasePowers
