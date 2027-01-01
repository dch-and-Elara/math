import Article.Branch

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {X Y : Vel I} {j l : I}

open Filter

omit [Fintype I] in
theorem curve_limit (K : Mat I) (X : Vel I) : Tendsto (curve K X) (𝓝[>] 0) (𝓝 K) := by
  have c : Continuous (curve K X) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [curve,step,phase,Pi.smul_apply,smul_eq_mul]
    fun_prop
  simpa [curve] using (c.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto

theorem lower (a : 2≤q) (n : Fintype.card I=2*q) (s : Seed q 2 o K)
    (b : X∉cone q o K) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), c*t ≤ distance q o (curve K X t) := by
  have j := s.torus.on
  obtain ⟨r,p,u⟩ := Metric.mem_nhds_iff.mp ((cone_closed q o K).isOpen_compl.mem_nhds b)
  obtain ⟨e,k,g⟩ := Metric.mem_nhds_iff.mp (scaled_probe a n s)
  have m : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
  have v := (curve_limit K X).eventually (Metric.ball_mem_nhds K (show 0<e/2 by linarith))
  have w := (probe_limit j X).eventually (Metric.ball_mem_nhds X (show 0<r/2 by linarith))
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), t<e/r :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos k p))
  refine ⟨r/2,by linarith,?_⟩
  filter_upwards [m,v,w,h] with t t0 y z l
  rw [distance,Metric.le_infDist (show (locus q o).Nonempty from ⟨K,s.exact⟩)]
  intro H d
  by_contra! f
  have i : H∈Metric.ball K e := by
    rw [Metric.mem_ball]
    rw [dist_comm] at f
    linarith [dist_triangle H (curve K X t) K,(lt_div_iff₀ p).mp l]
  have o' := g i d (t⁻¹)
  refine (u (show t⁻¹ • probe K H∈Metric.ball X r from ?_)) o'
  rw [Metric.mem_ball]
  refine lt_of_le_of_lt (dist_triangle _ (t⁻¹ • probe K (curve K X t)) _) ?_
  have e : dist (t⁻¹ • probe K H) (t⁻¹ • probe K (curve K X t)) < r/2 := by
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr t0),
      ←div_eq_inv_mul,div_lt_iff₀ t0]
    rw [dist_comm,dist_eq_norm] at f
    exact (probe_le j _ _).trans_lt f
  linarith

end
end PhasePowers
