import Article.Local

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
theorem compact_torus (o : I) : IsCompact {H : Mat I | Torus o H} := by
  have k : IsCompact {H : Mat I | Cells H} := by
    refine isCompact_pi_infinite (s:=fun _ : I => {h : I→ℂ | UnitVec h}) ?_
    intro i
    refine isCompact_pi_infinite (s:=fun _ : I => {z : ℂ | On z}) ?_
    intro j
    simpa [Metric.sphere,On] using isCompact_sphere (0:ℂ) 1
  have b : {H : Mat I | Torus o H} = {H | Cells H} ∩
      ({H : Mat I | ∀ j,H o j=1} ∩ {H : Mat I | ∀ i,H i o=1}) := by
    ext H;exact ⟨fun a => ⟨a.on,a.row,a.col⟩,fun a => ⟨a.1,a.2.1,a.2.2⟩⟩
  rw [b];apply k.inter_right
  simp only [Set.ofPred_forall]
  apply IsClosed.inter <;> apply isClosed_iInter <;> intro i <;> apply isClosed_eq <;> fun_prop

theorem continuous_errors (q : ℕ) (a : Cells H) : ContinuousAt (errors q) H := by
  refine continuousAt_pi.mpr fun k => continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  by_cases v : 0<k.val ∧ i≠j
  · simp only [errors,ite_eq_left v,sums,quot]
    have h := fun (i j : I) => (a i j).nz
    fun_prop (disch:=exact h _ _)
  simp only [errors,ite_eq_right v];fun_prop

theorem continuous_residual (q : ℕ) (a : Cells H) : ContinuousAt (residual q) H :=
  (continuous_errors q a).norm.max
    (((continuous_errors q (H:=tr H) (fun i j => a j i)).comp
      (show ContinuousAt tr H by exact (show Continuous (tr (I:=I)) by unfold tr;fun_prop).continuousAt)).norm)

theorem bound_at (a : 2≤q) (n : Fintype.card I=2*q) (u : AllPass q o)
    (k : (locus q o).Nonempty) (t : Torus o H) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ K in 𝓝 H,Torus o K → distance q o K ≤ C*residual q K := by
  by_cases z : residual q H=0
  · have b := (residual_zero t).mp z
    exact local_linear b (integrate a n b (u _))
  have m := (nonneg q H).lt_of_ne (Ne.symm z)
  refine ⟨4/residual q H,by positivity,?_⟩
  filter_upwards [(continuous_residual q t.on).eventually
    (Ioi_mem_nhds (show residual q H/2<residual q H by linarith))] with Y y r
  change residual q H/2<residual q Y at y
  refine (diameter r k).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ m];linarith

theorem global_linear (a : 2≤q) (n : Fintype.card I=2*q) (u : AllPass q o)
    (k : (locus q o).Nonempty) :
    ∃ C : ℝ,0<C ∧ ∀ H,Torus o H → distance q o H ≤ C*residual q H := by
  let B := fun s : Set (Mat I) => ∃ C : ℝ,0<C ∧ ∀ H∈s,distance q o H ≤ C*residual q H
  refine (compact_torus o).induction_on (p:=B) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,by simp⟩
  · rintro s t h ⟨c,p,r⟩;exact ⟨c,p,fun H m => r H (h m)⟩
  · rintro s t ⟨c,p,r⟩ ⟨d,l,e⟩
    refine ⟨max c d,p.trans_le (le_max_left _ _),?_⟩
    rintro H (m|m)
    · exact (r H m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (nonneg _ _))
    exact (e H m).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (nonneg _ _))
  intro x h
  obtain ⟨c,p,r⟩ := bound_at a n u k h
  refine ⟨{H | distance q o H ≤ c*residual q H},?_,c,p,fun _ v => v⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds r,self_mem_nhdsWithin] with H g v using g v

#print axioms global_linear

end
end PhasePowers
