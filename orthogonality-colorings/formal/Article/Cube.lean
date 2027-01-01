import Mathlib.Data.Finset.SymmDiff
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! Vertices are indexed by the set of coordinates having sign -1.
The sign map parametrizes the entire real sign cube without repetitions. -/
namespace OrthoColor
open Finset
open scoped symmDiff Matrix
noncomputable section
set_option maxHeartbeats 650000

abbrev Vertex (n : ℕ) := Finset (Fin n)
abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
variable {n d c : ℕ}

def coord (x : Vertex n) (i : Fin n) : ℝ := if i ∈ x then -1 else 1

def encode (x : Vertex n) : {v : Fin n → ℝ // ∀ i, v i = 1 ∨ v i = -1} :=
  ⟨coord x,fun i => by unfold coord;split <;> simp⟩

theorem sign_bijective (n : ℕ) : Function.Bijective (encode (n:=n)) := by
  constructor
  · intro x y h
    ext i
    have hi := congrFun (congrArg Subtype.val h) i
    change coord x i = coord y i at hi
    by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp_all [coord] <;> norm_num at hi
  · rintro ⟨v,hv⟩
    refine ⟨univ.filter (fun i => v i = -1),Subtype.ext (funext fun i => ?_)⟩
    change coord _ i = v i
    rcases hv i with e|e <;> simp [coord,e]; norm_num

def Adj (x y : Vertex n) : Prop := ∑ i, coord x i * coord y i = 0

structure Coloring (n d c : ℕ) where
  P : Fin c → Vertex n → Op d
  herm : ∀ a x, (P a x)ᴴ = P a x
  idem : ∀ a x, P a x * P a x = P a x
  cover : ∀ x, ∑ a, P a x = 1
  edge : ∀ a x y, Adj x y → P a x * P a y = 0

def Admits (n d c : ℕ) : Prop := Nonempty (Coloring n d c)

def χ (s x : Vertex n) : ℝ := ∏ i ∈ s, coord x i

@[simp] theorem coord_sq (x : Vertex n) (i : Fin n) : coord x i * coord x i = 1 := by
  unfold coord; split <;> norm_num

theorem coord_diff (x y : Vertex n) (i : Fin n) :
    coord (x ∆ y) i = coord x i * coord y i := by
  by_cases h : i ∈ x <;> by_cases g : i ∈ y <;> simp [coord,mem_symmDiff,h,g]

@[simp] theorem χ_empty (x : Vertex n) : χ ∅ x = 1 := by simp [χ]

@[simp] theorem χ_single (x : Vertex n) (i : Fin n) : χ {i} x = coord x i := by simp [χ]

theorem χ_pair (x : Vertex n) {i j : Fin n} (h : i ≠ j) :
    χ {i,j} x = coord x i * coord x j := by simp [χ,h]

theorem χ_count (s x : Vertex n) : χ s x = (-1:ℝ)^(s ∩ x).card := by
  rw [χ,show s ∩ x = s.filter (· ∈ x) by ext;simp,←prod_const,prod_filter]
  rfl

theorem χ_symm (s x : Vertex n) : χ s x = χ x s := by rw [χ_count,χ_count,inter_comm]
theorem χ_diff (s x y : Vertex n) : χ s (x ∆ y) = χ s x * χ s y := by
  simp only [χ,coord_diff,prod_mul_distrib]
theorem χ_diff_left (s t x : Vertex n) : χ (s ∆ t) x = χ s x * χ t x := by
  rw [χ_symm,χ_diff,χ_symm x s,χ_symm x t]

@[simp] theorem χ_sq (s x : Vertex n) : χ s x * χ s x = 1 := by
  rw [←χ_diff_left];simp

def trans (z : Vertex n) : Vertex n ≃ Vertex n where
  toFun x := x ∆ z
  invFun x := x ∆ z
  left_inv _ := symmDiff_symmDiff_cancel_right _ _
  right_inv _ := symmDiff_symmDiff_cancel_right _ _

abbrev bal (n : ℕ) := powersetCard (n/2) (univ : Vertex n)

theorem coord_sum (z : Vertex n) : ∑ i, coord z i = (n:ℝ) - 2*z.card := by
  have e (i) : coord z i = 1 - 2 * (if i ∈ z then 1 else 0) := by
    unfold coord;split <;> norm_num
  simp_rw [e]
  rw [sum_sub_distrib,←mul_sum,sum_boole]
  simp

theorem balanced (hn : 2 ∣ n) {z : Vertex n} (hz : z ∈ bal n) :
    ∑ i, coord z i = 0 := by
  rw [coord_sum,(mem_powersetCard.mp hz).2,←Nat.cast_ofNat (R:=ℝ) (n:=2),←Nat.cast_mul,
    Nat.mul_div_cancel' hn,sub_self]

theorem adjacent (hn : 2 ∣ n) {z : Vertex n} (hz : z ∈ bal n) (x : Vertex n) :
    Adj x (x ∆ z) := by
  simp only [Adj,coord_diff,←mul_assoc,coord_sq,one_mul]
  exact balanced hn hz

theorem bal_pos (n : ℕ) : (0:ℝ) < (bal n).card := by
  exact_mod_cast (show 0 < (bal n).card by
    rw [bal,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_pos (Nat.div_le_self n 2))

end
end OrthoColor
