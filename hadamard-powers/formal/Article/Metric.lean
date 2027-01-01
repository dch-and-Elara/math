import Article.Classification

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

abbrev Out (q : ℕ) (I : Type) := Fin q→I→I→ℂ

def errors (q : ℕ) (H : Mat I) : Out q I :=
  fun k i h => if 0<k.val ∧ i≠h then sums H k.val i h else 0

def residual (q : ℕ) (H : Mat I) := max ‖errors q H‖ ‖errors q (tr H)‖
def locus (q : ℕ) (o : I) := {H : Mat I | Solution q o H}
def distance (q : ℕ) (o : I) (H : Mat I) := Metric.infDist H (locus q o)

theorem error_le (a : 0≤ε) :
    ‖errors q H‖ ≤ ε ↔ Approx q ε H := by
  simp only [pi_norm_le_iff_of_nonneg a]
  constructor
  · intro h i j d k y z
    have m := h ⟨k,z⟩ i j
    rw [errors,ite_eq_left (show 0<k ∧ i≠j from ⟨y,d⟩)] at m
    exact m
  intro m k i h
  rw [errors];split
  next u => exact m _ _ u.2 k u.1 k.isLt
  simpa

theorem error_zero : errors q H=0 ↔ Rows q H := by
  rw [←norm_le_zero_iff,error_le le_rfl]
  simp only [Approx,Moment,norm_le_zero_iff,Rows,sums]

theorem nonneg (q : ℕ) (H : Mat I) : 0 ≤ residual q H :=
  (norm_nonneg _).trans (le_max_left _ _)

theorem residual_le (a : 0≤ε) : residual q H≤ε ↔ Approx q ε H ∧ Approx q ε (tr H) := by
  rw [residual,max_le_iff,error_le a,error_le a]

theorem actual (q : ℕ) (H : Mat I) :
    Approx q (residual q H) H ∧ Approx q (residual q H) (tr H) :=
  (residual_le (nonneg q H)).mp le_rfl

theorem residual_zero (h : Torus o H) : residual q H=0 ↔ Solution q o H := by
  rw [le_antisymm_iff,and_iff_left (nonneg _ _),residual,max_le_iff,
    norm_le_zero_iff,norm_le_zero_iff,error_zero,error_zero]
  exact ⟨fun a => ⟨h,a.1⟩,fun a => ⟨a.2,a.flip.2⟩⟩

theorem norm_le (a : 0≤ε) : ‖H-K‖≤ε ↔ ∀ i j,‖H i j-K i j‖≤ε := by
  simp only [pi_norm_le_iff_of_nonneg a,Pi.sub_apply]

theorem Snap.bound {t : ℝ} (a : Snap q t o H K) (r : 0≤t) (p : 0<q) :
    ‖H-K‖ ≤ t/q := by
  rw [norm_le (by positivity)]
  exact fun i j => (le_div_iff₀ (by positivity : (0:ℝ)<q)).mpr
    (by rw [mul_comm];exact a.close i j)

theorem Solutions_near (a : Torus o H) (b : Torus o K) : ‖H-K‖≤2 :=
  (norm_le (by norm_num)).mpr (fun i j => (a.on _ _).range (b.on _ _))

theorem shift_norm (H K : Mat I) (R S : Finset I) (a : On z) :
    ‖twist H R S z - twist K R S z‖=‖H-K‖ := by
  have r (i j) :
      ‖twist H R S z i j - twist K R S z i j‖=‖H i j - K i j‖ := by
    unfold twist;split
    · rw [←sub_mul,norm_mul,a.norm,mul_one]
    rfl
  apply le_antisymm
  · rw [norm_le (norm_nonneg _)]
    simp only [r];exact (norm_le (norm_nonneg _)).mp le_rfl
  rw [norm_le (norm_nonneg _)]
  simpa only [r] using (norm_le (norm_nonneg _)).mp
    (le_refl ‖twist H R S z-twist K R S z‖)

theorem distance_le (h : Solution q o K) (H : Mat I) : distance q o H ≤ ‖H-K‖ := by
  rw [←dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (show K∈locus q o from h)

theorem Ready.recover (d : Ready q ε δ o H) :
    ∃ B, Solution q o B ∧ ‖H-B‖ ≤ 130*δ/q := by
  rcases d.dichotomy with ⟨K,a,b⟩|⟨i,z,K,_,u,_,a,b,c⟩
  · exact ⟨K,a.exact,b.bound (by linarith [d.dn]) d.pos⟩
  refine ⟨_,a.twisted b u,?_⟩
  have k := c.bound (by linarith [d.dn]) d.pos
  rw [←shift_norm _ _ _ _ u,twist_mul,inv_mul_cancel₀ u.nz,twist_one] at k
  exact k.trans (div_le_div_of_nonneg_right (by linarith [d.dn]) (by positivity))

end
end PhasePowers
