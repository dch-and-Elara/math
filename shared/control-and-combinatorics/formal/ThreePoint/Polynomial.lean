import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reflection for exact trivariate polynomial identities. The finite expansion
is used in the soundness proof only. Closed certificates reduce with integers. -/
namespace Journal.Packed

inductive Poly where
  | term (c : ℤ) (i j k : ℕ)
  | plus (p q : Poly)
  | times (p q : Poly)

namespace Poly

def degree : Poly → ℕ
  | term _ i j k => i + j + k
  | plus p q => max p.degree q.degree
  | times p q => p.degree + q.degree

def weight : Poly → ℕ
  | term c _ _ _ => c.natAbs
  | plus p q => p.weight + q.weight
  | times p q => p.weight * q.weight

def key (i j k : ℕ) := i + 15 * j + 225 * k

def pack (B : ℤ) : Poly → ℤ
  | term c i j k => c * B ^ key i j k
  | plus p q => pack B p + pack B q
  | times p q => pack B p * pack B q

noncomputable def atPoint (u v w : ℝ) : Poly → ℝ
  | term c i j k => (c : ℝ) * (u ^ i * v ^ j * w ^ k)
  | plus p q => atPoint u v w p + atPoint u v w q
  | times p q => atPoint u v w p * atPoint u v w q

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

theorem expand (p : Poly) (B : ℤ) (u v w : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℤ) (i j k : ι → ℕ),
      (∀ t, i t + j t + k t ≤ p.degree) ∧
      (∑ t, |a t|) = (p.weight : ℤ) ∧
      (∑ t, a t * B ^ key (i t) (j t) (k t)) = p.pack B ∧
      (∑ t, (a t : ℝ) * (u ^ i t * v ^ j t * w ^ k t)) = p.atPoint u v w := by
  induction p with
  | term c i j k =>
    refine ⟨Unit,inferInstance,fun _ => c,fun _ => i,fun _ => j,fun _ => k,?_⟩
    simp [pack,degree,weight,atPoint]
  | plus p q hp hq =>
    obtain ⟨I,fi,a,i,j,k,hd,ha,hb,hv⟩ := hp
    obtain ⟨J,fj,b,l,m,n,he,hc,hf,hw⟩ := hq
    refine ⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim i l,Sum.elim j m,Sum.elim k n,?_,?_,?_,?_⟩
    · rintro (t|t)
      · exact (hd t).trans (le_max_left _ _)
      · exact (he t).trans (le_max_right _ _)
    · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ha,hc,weight,Nat.cast_add]
    · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hb,hf,pack]
    · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hv,hw,atPoint]
  | times p q hp hq =>
    obtain ⟨I,fi,a,i,j,k,hd,ha,hb,hv⟩ := hp
    obtain ⟨J,fj,b,l,m,n,he,hc,hf,hw⟩ := hq
    refine ⟨I × J,inferInstance,fun t => a t.1 * b t.2,fun t => i t.1 + l t.2,
      fun t => j t.1 + m t.2,fun t => k t.1 + n t.2,?_,?_,?_,?_⟩
    · intro t
      simp only [degree]
      have h := hd t.1
      have h' := he t.2
      omega
    · rw [weight,Nat.cast_mul,← ha,← hc,Fintype.sum_prod_type,Finset.sum_mul_sum]
      simp only [abs_mul]
    · rw [pack,← hb,← hf,Fintype.sum_prod_type,Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      have h : key (i s + l t) (j s + m t) (k s + n t) =
          key (i s) (j s) (k s) + key (l t) (m t) (n t) := by unfold key; omega
      rw [h,pow_add]
      ring
    · rw [atPoint,← hv,← hw,Fintype.sum_prod_type,Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      simp only [pow_add,Int.cast_mul]
      ring

theorem bound (p : Poly) {u v w : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    |p.atPoint u v w| ≤ p.weight := by
  induction p with
  | term c i j k =>
    simp only [atPoint,abs_mul,abs_pow,weight]
    have h : |u| ^ i * |v| ^ j * |w| ^ k ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hu) (by positivity)
        (pow_le_one₀ (abs_nonneg _) hv)) (by positivity) (pow_le_one₀ (abs_nonneg _) hw)
    simpa using mul_le_mul_of_nonneg_left h (abs_nonneg (c : ℝ))
  | plus p q hp hq =>
    rw [atPoint,weight,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | times p q hp hq =>
    rw [atPoint,weight,Nat.cast_mul,abs_mul]
    exact mul_le_mul hp hq (abs_nonneg _) (by positivity)

end Poly
end Journal.Packed
