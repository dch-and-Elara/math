import Elongation.Balanced
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

namespace Seven.Elongation
open scoped Classical
noncomputable section
variable {k t a b : ℕ}

def Cover (k t a b : ℕ) (c : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → Ground k t → Prop) (w : I → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, valid a b (p i)) ∧
    (∀ z, 1 ≤ ∑ i, (if p i z then w i else 0)) ∧ ∑ i, w i = c

def Fractional (k t a b : ℕ) (q : ℝ) : Prop :=
  Cover k t a b q ∧ ∀ c, Cover k t a b c → q ≤ c

lemma sum_weight {E : Type} [Fintype E] (p : E → Prop) (w : ℝ) :
    (∑ z, if p z then w else 0) = mass p * w := by
  unfold mass
  rw [Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

theorem fractional_optimum (hk : 2 ≤ k) (ht : 0 < t) :
    Fractional k t a b ((↑(3*k*t) : ℝ) / bound k t a b) := by
  have hr : 0 < bound k t a b := by unfold bound; apply lt_min <;> positivity
  have hr' : (0 : ℝ) < bound k t a b := by exact_mod_cast hr
  rw [← card_ground (t:=t) hk]
  constructor
  · obtain ⟨I,fi,p,h,hh,hv,hm,hf⟩ := balanced hk ht a b
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    refine ⟨I,fi,p,fun _ => 1 / h,fun _ => by positivity,hv,?_,?_⟩
    · intro z
      rw [sum_weight (fun i => p i z), show mass (fun i => p i z) = h from hf z]
      exact le_of_eq (by field_simp)
    · have eq : Fintype.card (Ground k t) * h = Fintype.card I * bound k t a b := by
        calc
          _ = ∑ z, ∑ i, (if p i z then 1 else 0 : ℕ) := by simp only [hf,Finset.sum_const,
            Finset.card_univ,smul_eq_mul]
          _ = _ := by
            rw [Finset.sum_comm]
            change (∑ i, mass (p i)) = _
            simp [hm]
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one,
        div_eq_div_iff hh'.ne' hr'.ne']
      exact_mod_cast eq.symm
  · rintro c ⟨I,fi,p,w,hw,hv,hc,rfl⟩
    rw [div_le_iff₀ hr',mul_comm,Finset.mul_sum]
    calc
      _ = ∑ _ : Ground k t, (1 : ℝ) := by simp
      _ ≤ ∑ z, ∑ i, (if p i z then w i else 0) := Finset.sum_le_sum fun z _ => hc z
      _ ≤ _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro i _
        rw [sum_weight]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mass_cap hk _ (hv i))) (hw i)

#print axioms fractional_optimum
end
end Seven.Elongation
