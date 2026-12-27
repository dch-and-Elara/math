import Network.SourceNuclearAlignment
import Network.SourceCommonScale
import Network.SourceAlignPorts

noncomputable section
namespace Network.Source
open Align Finset MeasureTheory

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

abbrev PortCoord (v : Fin n) :=
  (Σ i : G.raw v, Fin (d i)) ⊕ (Σ w : G.incoming v, Fin (outputDim G d b w))

private def unpackPorts (v : Fin n) (z : Vec (PortCoord G (d := d) (b := b) v)) :
    Inputs G (fun i => Block (d i)) (fun w => Block (outputDim G d b w)) v :=
  (fun i k => z (.inl ⟨i,k⟩), fun w k => z (.inr ⟨w,k⟩))

def gaussianPorts (f : Analog G d b) (v : Fin n) (x : Vec (SourceCoord d)) :
    Vec (PortCoord G (d := d) (b := b) v) :=
  let raw := unflatten (φ ∘ x)
  Sum.elim (fun i => raw i.1 i.2) (fun w => run G f raw w.1 w.2)

def gaussianGate (f : Analog G d b) (v : Fin n) :
    Vec (PortCoord G (d := d) (b := b) v) → Block (outputDim G d b v) :=
  f v ∘ unpackPorts G v

theorem gaussianGate_ports (f : Analog G d b) (v : Fin n) (x : Vec (SourceCoord d)) :
    gaussianGate G f v (gaussianPorts G f v x) = run G f (unflatten (φ ∘ x)) v := by
  rw [run_ports]
  rfl

def portGain (L : Fin n → NNReal) (v : Fin n) : ℝ := 1 + ∑ w : G.incoming v, (runGain G L w : ℝ)

theorem portGain_nonneg (L : Fin n → NNReal) (v : Fin n) : 0 ≤ portGain G L v := by
  unfold portGain
  positivity

theorem gaussianPorts_lip (C : Chaos) {f : Analog G d b} {L : Fin n → NNReal} (hL : Gains G L f)
    (v : Fin n) : Lip (gaussianPorts G f v) (portGain G L v) := by
  intro x y r hr h p
  have hr' : r ≤ portGain G L v * r := by
    apply le_mul_of_one_le_left hr
    unfold portGain
    exact le_add_of_nonneg_right (sum_nonneg fun w _ => (runGain G L w).coe_nonneg)
  have hraw : dist (unflatten (φ ∘ x)) (unflatten (φ ∘ y)) ≤ r :=
    (dist_pi_le_iff hr).mpr fun i => (dist_pi_le_iff hr).mpr fun k => by
      rw [Real.dist_eq]
      exact (C.contraction (x ⟨i,k⟩) (y ⟨i,k⟩)).trans (h ⟨i,k⟩)
  rcases p with ⟨i,k⟩ | ⟨w,k⟩
  · exact ((C.contraction (x ⟨i,k⟩) (y ⟨i,k⟩)).trans (h ⟨i,k⟩)).trans hr'
  · rw [← Real.dist_eq]
    have hw : (runGain G L w : ℝ) ≤ portGain G L v := by
      unfold portGain
      have hsum := single_le_sum (f := fun u : G.incoming v => (runGain G L u : ℝ))
        (fun u _ => (runGain G L u).coe_nonneg) (mem_univ w)
      linarith
    exact (dist_le_pi_dist _ _ k).trans (((run_gain G hL w).dist_le_mul _ _).trans
      (mul_le_mul hw hraw dist_nonneg (portGain_nonneg G L v)))

theorem gaussianGate_lip {f : Analog G d b} {L : Fin n → NNReal} (hL : Gains G L f)
    (v : Fin n) : Lip (gaussianGate G f v) (L v : ℝ) := by
  intro x y r hr h k
  have hp : dist (unpackPorts G v x) (unpackPorts G v y) ≤ r := by
    rw [Prod.dist_eq,max_le_iff]
    exact ⟨(dist_pi_le_iff hr).mpr fun i => (dist_pi_le_iff hr).mpr fun j => by
        simpa only [unpackPorts,Real.dist_eq] using h (.inl ⟨i,j⟩),
      (dist_pi_le_iff hr).mpr fun w => (dist_pi_le_iff hr).mpr fun j => by
        simpa only [unpackPorts,Real.dist_eq] using h (.inr ⟨w,j⟩)⟩
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist _ _ k).trans (((hL v).dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left hp (L v).coe_nonneg))

/-- One base point and dyadic scale control the realized inputs of every gate. -/
theorem gaussian_dag_scale_point (C : Chaos) {f : Analog G d b} {L : Fin n → NNReal} (hL : Gains G L f)
    (start m : ℕ) (hm : 0 < m) {loss : Vec (SourceCoord d) → ℝ} (hloss : Integrable loss (γ _)) :
    ∃ k ∈ range m, ∃ x, ∑ v, remAvg (gaussianPorts G f v) (step (start+k+1)) x + loss x ≤
      2*(∑ v, size (PortCoord G (d := d) (b := b) v)*(portGain G L v)^2)/(m:ℝ) + avg loss := by
  obtain ⟨k,hk,hR⟩ := gaussian_family_scale C (gaussianPorts G f) (portGain G L)
    (portGain_nonneg G L) (gaussianPorts_lip G C hL) start m hm
  obtain ⟨x,hx⟩ := gaussian_family_point C (gaussianPorts G f) (portGain G L)
    (portGain_nonneg G L) (gaussianPorts_lip G C hL) (step_pos _) (step_one _) hloss
  exact ⟨k,hk,x,hx.trans (add_le_add_left hR _)⟩

/-- The nuclear estimate at the actual authorized input of an arbitrary DAG gate. -/
theorem gaussian_dag_cut (C : Chaos) (M : NormalMGF) (H : SVD)
    {f : Analog G d b} {L : Fin n → NNReal} (hL : Gains G L f) (v : Fin n)
    {t τ W N : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hτ : 0 < τ) (hτ' : τ ≤ 1/2)
    (hi : size (SourceCoord d) ≤ W*N) (hb : size (PortCoord G (d := d) (b := b) v) ≤ W*N)
    (ho : size (Fin (outputDim G d b v)) ≤ W*N) (x : Vec (SourceCoord d)) :
    let a := -Real.log τ
    let lam := Real.sqrt (τ*(1+a))
    let J := first (gaussianPorts G f v) t x
    let A := first (fun z => run G f (unflatten (φ ∘ z)) v) t x
    ∃ (T : Mat (PortCoord G (d := d) (b := b) v) (SourceCoord d)) (P : Mat (SourceCoord d) (SourceCoord d)),
      Orth P ∧ Bound T τ⁻¹ ∧ Bound (J.comp P) τ ∧ T.comp J = LinearMap.id-P ∧
      nuclearDual (A.comp P) ≤
        W*N*(Real.sqrt τ*((1+(L v : ℝ)^2)/2) + lam*((L v * portGain G L v)^2+(L v : ℝ)^2+4)) +
        (2*a/(τ*lam))*remAvg (gaussianPorts G f v) t x := by
  have hh := node_nuclear_cut C M H (portGain_nonneg G L v) (gaussianPorts_lip G C hL v)
    (L v).coe_nonneg (gaussianGate_lip G hL v) ht ht' hτ hτ' hi hb ho x
  simpa only [Function.comp_def,gaussianGate_ports] using hh

#print axioms Network.Source.gaussian_dag_scale_point
#print axioms Network.Source.gaussian_dag_cut
end Network.Source
