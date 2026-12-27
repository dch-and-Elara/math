import Ising.Upper
import Mathlib.Analysis.SpecificLimits.Basic

namespace Ising

open Finset Filter
open scoped BigOperators Topology

/-- Words for the leaves of a rooted b-ary tree. A regular (b+1)-tree
contains such a rooted subtree after omitting the branch above the root. -/
def Leaves (b : ℕ) : ℕ → Type
  | 0 => PUnit
  | r + 1 => Fin b × Leaves b r

instance (b : ℕ) : (r : ℕ) → Fintype (Leaves b r)
  | 0 => inferInstanceAs (Fintype PUnit)
  | r + 1 => by
    letI : Fintype (Leaves b r) := Ising.instFintypeLeaves b r
    exact inferInstanceAs (Fintype (Fin b × Leaves b r))

lemma card_leaves (b r : ℕ) : Fintype.card (Leaves b r) = b^r := by
  induction r with
  | zero => rfl
  | succ r hr =>
    change Fintype.card (Fin b × Leaves b r) = b^(r+1)
    rw [Fintype.card_prod, Fintype.card_fin, hr, pow_succ, mul_comm]

/-- Distance between leaves in the word tree, determined by the first
branch at which the two words disagree. -/
def leafDistance (b : ℕ) : (r : ℕ) → Leaves b r → Leaves b r → ℕ
  | 0, _, _ => 0
  | r+1, s, t =>
    if s.1 = t.1 then leafDistance b r s.2 t.2 else 2 * (r+1)

noncomputable def leafRow (b r : ℕ) (θ : ℝ) (s : Leaves b r) : ℝ :=
  ∑ t : Leaves b r, θ ^ leafDistance b r s t

theorem leaf_row_succ (b r : ℕ) (θ : ℝ) (s : Fin b × Leaves b r) :
    leafRow b (r+1) θ s =
      leafRow b r θ s.2 + ((b-1 : ℕ) : ℝ) * ((b : ℝ)^r * θ^(2*(r+1))) := by
  classical
  unfold leafRow
  change (∑ t : Fin b × Leaves b r, θ ^ leafDistance b (r+1) s t) = _
  rw [Fintype.sum_prod_type, ← sum_erase_add _ _ (mem_univ s.1)]
  have hCard : ((univ : Finset (Fin b)).erase s.1).card = b-1 := by
    rw [card_erase_of_mem (mem_univ s.1), card_univ, Fintype.card_fin]
  have hsum : (∑ i ∈ (univ : Finset (Fin b)).erase s.1,
      ∑ t : Leaves b r, θ ^ leafDistance b (r+1) s (i,t)) =
      ((b-1 : ℕ) : ℝ) * ((b : ℝ)^r * θ^(2*(r+1))) := by
    calc
      _ = ∑ _i ∈ (univ : Finset (Fin b)).erase s.1, (b : ℝ)^r * θ^(2*(r+1)) := by
        apply sum_congr rfl
        intro i hi
        have hi' := (mem_erase.mp hi).1
        simp [leafDistance, Ne.symm hi', sum_const, nsmul_eq_mul, card_leaves]
      _ = _ := by simp [sum_const, nsmul_eq_mul, hCard]
  simp only [leafDistance] at *
  rw [hsum, add_comm]
  simp

theorem leaf_row_critical (b r : ℕ) (θ : ℝ) (hθ : (b : ℝ) * θ^2 = 1) (s : Leaves b r) :
    leafRow b r θ s = 1 + (r : ℝ) * (((b-1 : ℕ) : ℝ) * θ^2) := by
  induction r with
  | zero => simp [leafRow, leafDistance, card_leaves]
  | succ r ih =>
    change leafRow b (r+1) θ (s.1, s.2) = _
    rw [leaf_row_succ, ih]
    have hexp : (b : ℝ)^r * θ^(2*(r+1)) = θ^2 := by
      rw [pow_mul, pow_succ, ← mul_assoc, ← mul_pow, hθ, one_pow, one_mul]
    rw [hexp, Nat.cast_succ]
    ring

/-- A lower bound from the leaf block of a larger correlation matrix. This
lemma takes the distance-kernel formula on those sites as an explicit premise. -/
theorem critical_leaf_block_norm {V : Type*} [Fintype V] [DecidableEq V]
    (J : Interaction V) (b r : ℕ) (hb : 0 < b)
    (θ : ℝ) (hθ : (b : ℝ) * θ^2 = 1) (e : Leaves b r ↪ V)
    (hK : ∀ x y, corr J (e x) (e y) = θ ^ leafDistance b r x y) :
    1 + (r : ℝ) * (((b-1 : ℕ) : ℝ) * θ^2) ≤ matrixNorm (correlationMatrix J) := by
  classical
  let U := (univ : Finset (Leaves b r)).map e
  let a (i : V) : ℝ := if i ∈ U then 1 else 0
  have hsum (F : V → ℝ) : (∑ i, a i * F i) = ∑ x : Leaves b r, F (e x) := by
    simp only [a, ite_mul, one_mul, zero_mul, ← sum_filter]
    have hU : (univ : Finset V).filter (fun i ↦ i ∈ U) = U := by ext; simp
    rw [hU]
    exact sum_map _ _ _
  have hsq : ∑ i, (a i)^2 = Fintype.card (Leaves b r) := by
    have hi i : a i^2 = a i * 1 := by by_cases h : i ∈ U <;> simp [a, h]
    simp only [hi]
    rw [hsum (fun _ ↦ 1)]
    simp [sum_const, nsmul_eq_mul]
  have hq : quad (correlationMatrix J) a =
      (Fintype.card (Leaves b r) : ℝ) * (1 + (r : ℝ) * (((b-1 : ℕ) : ℝ) * θ^2)) := by
    unfold quad
    rw [hsum]
    have hrow (x : Leaves b r) : (∑ j, corr J (e x) j * a j) = leafRow b r θ x := by
      simp only [mul_comm (corr J (e x) _)]
      rw [hsum]
      exact sum_congr rfl fun y _ ↦ hK x y
    simp_rw [correlationMatrix, hrow, leaf_row_critical b r θ hθ, sum_const, nsmul_eq_mul, card_univ]
  have hn : 0 < (Fintype.card (Leaves b r) : ℝ) := by
    rw [card_leaves, Nat.cast_pow]
    exact pow_pos (by exact_mod_cast hb) _
  have hh := quad_le_norm (correlationMatrix J) a
  rw [hq, hsq, mul_comm (Fintype.card (Leaves b r) : ℝ)] at hh
  exact le_of_mul_le_mul_right hh hn

theorem critical_leaf_blocks_diverge {V : ℕ → Type*}
    [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
    (J : ∀ r, Interaction (V r)) (b : ℕ) (hb : 1 < b)
    (θ : ℝ) (hθ : (b : ℝ) * θ^2 = 1) (e : ∀ r, Leaves b r ↪ V r)
    (hK : ∀ r x y, corr (J r) (e r x) (e r y) = θ ^ leafDistance b r x y) :
    Tendsto (fun r ↦ matrixNorm (correlationMatrix (J r))) atTop atTop := by
  have hθ2 : 0 < θ^2 := by
    rcases (sq_nonneg θ).eq_or_lt with he | hh
    · rw [← he, mul_zero] at hθ
      norm_num at hθ
    · exact hh
  have hcoef : 0 < (((b-1 : ℕ) : ℝ) * θ^2) := mul_pos (by exact_mod_cast (by omega : 0 < b-1)) hθ2
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_mul_const hcoef
  apply tendsto_atTop_mono (fun r ↦ critical_leaf_block_norm (J r) b r (by omega) θ hθ (e r) (hK r))
  exact tendsto_atTop_add_const_left atTop 1 ht

end Ising
