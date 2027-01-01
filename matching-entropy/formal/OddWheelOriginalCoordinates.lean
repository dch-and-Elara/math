import OddWheelActualAffineChart

/- Use exactly the same matching and law types as the chart. -/
namespace MFS.OddWheelWorstRoot
open Finset
noncomputable section
namespace Coordinates

def entropy {r : ℕ} (P : Law r) : ℝ := ∑ m,Real.negMulLog (P.weight m)
def H {r : ℕ} (P : Law r) : ℝ := ∑ i,Real.negMulLog (spoke P i)

theorem entropy_eq_spoke_entropy {r : ℕ} (P : Law r) : entropy P=H P := by
  unfold entropy H
  rw [sum_through_partner]
  simp only [spoke_weight]

def SameMarginals {r : ℕ} (P Q : Law r) : Prop :=
  ∀ i,spoke Q i=spoke P i ∧ rimMass Q i=rimMass P i

theorem true_fibre_maximum_entropy {r : ℕ} (P : Law r) :
    IsGreatest {a : ℝ | ∃ Q : Law r, SameMarginals P Q ∧ entropy Q=a} (H P) := by
  refine ⟨⟨P,(fun _=>⟨rfl,rfl⟩),entropy_eq_spoke_entropy P⟩,?_⟩
  rintro _ ⟨Q,hQ,rfl⟩
  have he := law_weights_determined_by_spokes Q P (fun i=>(hQ i).1)
  unfold entropy
  rw [he]
  exact le_of_eq (entropy_eq_spoke_entropy P)

abbrev Edge (r : ℕ) := Vertex r ⊕ Vertex r
def edgeMass {r : ℕ} (P : Law r) : Edge r→ℝ := Sum.elim (spoke P) (rimMass P)
def D {r : ℕ} (P : Law r) : ℝ := (∑ e,Real.negMulLog (edgeMass P e))-H P
def Whub {r : ℕ} (P : Law r) : ℝ :=
  ∑ e : Edge r, e.elim (fun _=>0) (fun i=>Real.negMulLog (1-rimMass P i))

theorem D_eq_rim_entropy_terms {r : ℕ} (P : Law r) :
    D P=∑ i,Real.negMulLog (rimMass P i) := by
  simp [D,H,Fintype.sum_sum_type,edgeMass]

theorem Whub_eq_rim_complement_terms {r : ℕ} (P : Law r) :
    Whub P=∑ i,Real.negMulLog (1-rimMass P i) := by
  simp [Whub,Fintype.sum_sum_type]

theorem original_L11_L15 {r : ℕ} (P : Law r) :
    (∀ j : Vertex r, ∃! M : Matching r, M.partner=j) ∧
    (∀ Q : Law r, (∀ i,spoke P i=spoke Q i) → P.weight=Q.weight) ∧
    IsGreatest {a : ℝ | ∃ Q : Law r, SameMarginals P Q ∧ entropy Q=a} (H P) ∧
    (∀ i,spoke P i=1-rimMass P (pred i)-rimMass P i) ∧
    (∑ i,rimMass P i)=(r:ℝ) ∧
    D P=(∑ i,Real.negMulLog (rimMass P i)) ∧
    Whub P=(∑ i,Real.negMulLog (1-rimMass P i)) :=
  ⟨each_partner_unique_matching,law_weights_determined_by_spokes P,true_fibre_maximum_entropy P,
    spoke_from_rim P,total_rim_mass P,D_eq_rim_entropy_terms P,Whub_eq_rim_complement_terms P⟩

#print axioms each_partner_unique_matching
#print axioms law_weights_determined_by_spokes
#print axioms law_for_every_spoke_vector
#print axioms true_fibre_maximum_entropy
#print axioms original_L11_L15
end Coordinates
end
end MFS.OddWheelWorstRoot
