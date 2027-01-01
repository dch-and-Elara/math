import Article.Walsh

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

theorem dim_orbit (a : Cells K) (t : Shape q o R S) (p : 0<q) :
    dimH (Orbit K R S)=1 := by
  obtain ⟨i,b,j,d⟩ := t.hit p
  let f : ℝ→Mat I := fun r => twist K R S (phase r)
  have r : Orbit K R S=Set.range f := by
    ext B
    constructor
    · rintro ⟨z,u,rfl⟩;exact ⟨z.arg,by simp [f,u.arg]⟩
    rintro ⟨x,rfl⟩;exact ⟨_,on_phase x,rfl⟩
  have c : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [f,dist_eq_norm,NNReal.coe_one,one_mul]
    rw [norm_le (norm_nonneg _)]
    intro u v
    by_cases k : u∈R ∧ v∈S
    · simp only [twist,ite_eq_left k,←mul_sub,(a u v).scale]
      rw [←(on_phase y).div_one,←phase_sub]
      exact chord _
    simp [twist,k]
  let g (B : Mat I) := probe K B i j
  have h : LipschitzWith 1 g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro B L
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
    exact (norm_le_pi_norm ((probe K B-probe K L) i) j).trans
      ((norm_le_pi_norm (probe K B-probe K L) i).trans (probe_le a B L))
  have m : Set.Ioo (-1:ℝ) 1 ⊆ g '' Orbit K R S := by
    intro y hy
    refine ⟨step K (Real.arcsin y • mask R S),?_,?_⟩
    · rw [rotation];exact ⟨_,on_phase _,rfl⟩
    unfold g
    rw [probe_step a,Pi.smul_apply,Pi.smul_apply,mask,ite_eq_left ⟨b,d⟩,smul_eq_mul,
      mul_one,Real.sin_arcsin hy.1.le hy.2.le]
  apply le_antisymm
  · rw [r,←Set.image_univ]
    exact (c.dimH_image_le _).trans_eq Real.dimH_univ
  have y := (dimH_mono m).trans (h.dimH_image_le _)
  rw [Real.dimH_of_mem_nhds (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one),
    Module.finrank_self,Nat.cast_one] at y
  exact y

theorem dimension (a : 2≤q) (n : Fintype.card I=2*q) (o : I) :
    dimH (locus q o) ≤ 1 ∧ (dimH (locus q o) = 1 ↔ (marks q o).Nonempty) := by
  have p : 0<q := by omega
  have e : dimH (locus q o)=⨆ m∈marks q o,dimH (family m) := by
    rw [finite_union a n,dimH_union,dimH_finite (finite_seeds p o),
      dimH_bUnion (finite_marks p o).countable];simp
  have r (m) (b : m∈marks q o) : dimH (family m)=1 := dim_orbit b.1.torus.on b.2.1 p
  have k : dimH (locus q o) ≤ 1 := by
    rw [e];exact iSup_le fun m => iSup_le fun b => (r m b).le
  refine ⟨k,?_,?_⟩
  · intro y
    by_contra z
    rw [Set.not_nonempty_iff_eq_empty.mp z] at e
    simp [y] at e
  rintro ⟨m,b⟩
  exact le_antisymm k (by rw [e];exact le_iSup_of_le m (le_iSup_of_le b (r m b).ge))

end
end PhasePowers
