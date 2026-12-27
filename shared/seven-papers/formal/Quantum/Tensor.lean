import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

open scoped BigOperators ComplexConjugate

namespace Quantum

abbrev Sq (ι : Type*) := Matrix ι ι ℂ

def hs {ι : Type*} [Fintype ι] (D A : Sq ι) : ℂ :=
  ∑ i, ∑ j, conj (D i j) * A i j

def outer {ι : Type*} (x y : ι → ℂ) : Sq ι := fun i j => x i * conj (y j)

def tensor {ι κ : Type*} [Fintype κ] (A : κ → Sq ι) : Sq (κ → ι) :=
  fun i j => ∏ k, A k (i k) (j k)

/-- Product of an off-diagonal matrix unit on differing coordinates
and the identity on the remaining coordinates. -/
def supportTest {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (a b : κ → ι) : Sq (κ → ι) :=
  fun i j => if ∀ k, if a k = b k then i k = j k else i k = a k ∧ j k = b k
    then 1 else 0

private def differences {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (a b : κ → ι) : Finset κ := Finset.univ.filter fun k => a k ≠ b k

theorem supportTest_detects {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (x y : (κ → ι) → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a b, hs (supportTest a b) (outer x y) ≠ 0 := by
  classical
  let S := (Finset.univ : Finset ((κ → ι) × (κ → ι))).filter
    fun p => x p.1 ≠ 0 ∧ y p.2 ≠ 0
  have hx' : ∃ a, x a ≠ 0 := by simpa [funext_iff] using hx
  have hy' : ∃ b, y b ≠ 0 := by simpa [funext_iff] using hy
  obtain ⟨a₀, ha₀⟩ := hx'
  obtain ⟨b₀, hb₀⟩ := hy'
  have hS : S.Nonempty := ⟨(a₀,b₀), by simp [S, ha₀, hb₀]⟩
  obtain ⟨⟨a,b⟩, hab, hmax⟩ :=
    S.exists_max_image (fun p => (differences p.1 p.2).card) hS
  have hab' : x a ≠ 0 ∧ y b ≠ 0 := by simpa [S] using hab
  have huniq (i j : κ → ι) (hi : x i ≠ 0) (hj : y j ≠ 0)
      (h : ∀ k, if a k = b k then i k = j k else i k = a k ∧ j k = b k) :
      i = a ∧ j = b := by
    have hi' : i = a := by
      funext k
      by_cases he : a k = b k
      · by_contra hn
        have hsub : differences a b ⊂ differences i b := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨?_, ?_⟩
          · intro l hl
            have hl' : a l ≠ b l := by simpa [differences] using hl
            have hil : i l = a l := (ite_eq_right hl' ▸ h l).1
            simp [differences, hil, hl']
          · intro eq
            have hk : k ∈ differences i b := by simpa [differences, ← he] using hn
            rw [← eq] at hk
            simp [differences, he] at hk
        have himax := hmax (i,b) (by simp [S, hi, hab'.2])
        exact (not_lt_of_ge himax) (Finset.card_lt_card hsub)
      · exact (ite_eq_right he ▸ h k).1
    refine ⟨hi', funext fun k => ?_⟩
    by_cases he : a k = b k
    · exact (ite_eq_left he ▸ h k).symm.trans (congrFun hi' k |>.trans he)
    · exact (ite_eq_right he ▸ h k).2
  refine ⟨a, b, ?_⟩
  have habtest : ∀ k, if a k = b k then a k = b k else a k = a k ∧ b k = b k := by
    intro k
    split <;> simp_all
  have hz (i j : κ → ι) (hne : i ≠ a ∨ j ≠ b) :
      conj (supportTest a b i j) * outer x y i j = 0 := by
    by_cases ht : ∀ k, if a k = b k then i k = j k else i k = a k ∧ j k = b k
    · by_cases hi : x i = 0
      · simp [outer, hi]
      · by_cases hj : y j = 0
        · simp [outer, hj]
        · exact False.elim (hne.elim (fun h => h (huniq i j hi hj ht).1)
            (fun h => h (huniq i j hi hj ht).2))
    · simp [supportTest, ht]
  unfold hs
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [supportTest, habtest, outer, hab'.1, hab'.2]
    · exact fun j _ h => hz a j (Or.inr h)
    · simp
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => hz i j (Or.inl hi)
  · simp

end Quantum

#print axioms Quantum.supportTest_detects
