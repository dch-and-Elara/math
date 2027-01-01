import Wild.Pair
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Module LinearMap
namespace Wild
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L]

set_option maxHeartbeats 800000

variable {r : ℕ}

abbrev det (z : Fin r → Fin r → L) : L := (Matrix.of z).det

theorem splitValue (u : Fin r → Fin r → L) (t : L) :
    det (Fin.cons (Fin.cons t (0 : Fin r → L))
      (fun i => Fin.cons 0 (u i)) : Fin (r+1) → Fin (r+1) → L) = t * det u := by
  unfold det
  rw [Matrix.det_succ_row _ 0, Finset.sum_eq_single 0]
  · simp [Matrix.submatrix, Matrix.of_apply]
  · intro i _ hi
    cases i using Fin.cases with
    | zero => contradiction
    | succ i => simp
  · simp

theorem blockZero {V : Submodule K (Fin r → L)} {D T : Submodule K L}
    {f : L →ₗ[K] K} (ht : ∀ x : L, x ∈ D ↔ ∀ t ∈ T, f (t*x) = 0)
    (h : ∀ z : Fin r → Fin r → L, (∀ i, z i ∈ V) → det z ∈ D)
    (z : Fin (r+1) → Fin (r+1) → L) (hz : ∀ i, z i ∈ range (block V T)) : f (det z) = 0 := by
  unfold det
  rw [Matrix.det_succ_column _ 0, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  let u := fun j : Fin r => fun k : Fin r => z (i.succAbove j) k.succ
  have he := (ht _).mp (h u (fun j => (blockMem (hz (i.succAbove j))).2)) _ (blockMem (hz i)).1
  rw [mul_assoc, ← map_one (algebraMap K L), ← map_neg, ← map_pow, ← Algebra.smul_def, map_smul]
  simp only [Fin.succAbove_zero]
  rw [show f ((Matrix.of z) i 0 * ((Matrix.of z).submatrix i.succAbove Fin.succ).det) = 0 from he,
    smul_zero]

theorem detBound [Infinite K] {V : Submodule K (Fin r → L)} {D : Submodule K L} (hr : 0 < r)
    (h : ∀ z : Fin r → Fin r → L, (∀ i, z i ∈ V) → det z ∈ D)
    (hb : ∀ c : L, (∀ z : Fin r → Fin r → L, (∀ i, z i ∈ V) → c * det z ∈ D) →
      ∃ a : K, algebraMap K L a = c) :
    finrank K V + 1 ≤ finrank K D + r := by
  have hdim (n : ℕ) : finrank K (Fin n → L) = n * finrank K L := by
    rw [finrank_pi_fintype]; simp
  by_cases hq : 1 < finrank K L
  · obtain ⟨f,T,ht,he⟩ := orth D
    have hsc (c : L) (hc : ∀ z : Fin (r+1) → Fin (r+1) → L,
        (∀ i, z i ∈ range (block V T)) → c * det z ∈ ker f) :
        ∃ a : K, algebraMap K L a = c := by
      apply hb
      intro z hz
      apply (he _).mpr
      intro t ht'
      let u : Fin (r+1) → Fin (r+1) → L := Fin.cons (Fin.cons t (0 : Fin r → L))
        (fun i => Fin.cons 0 (z i))
      have hh := hc u (by
        intro i
        cases i using Fin.cases with
        | zero => exact ⟨(⟨t,ht'⟩,0), by simp [u,block]⟩
        | succ i => exact ⟨(0,⟨z i,hz i⟩), by simp [u,block]⟩)
      rw [mem_ker, show det u = _ from splitValue z t, mul_left_comm] at hh
      exact hh
    have hle := hyperplane (V := range (block V T)) (D := ker f)
      Matrix.detRowAlternating (hdim (r+1)) (Nat.succ_pos _) hq (blockZero he h) hsc
    rw [blockRank] at hle
    omega
  have hv := V.finrank_le
  rw [hdim, show finrank K L = 1 from le_antisymm (not_lt.mp hq) finrank_pos, mul_one] at hv
  by_cases hv' : finrank K V < r
  · omega
  have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [hdim, show finrank K L = 1 from le_antisymm (not_lt.mp hq) finrank_pos, mul_one]
    omega)
  have hmem := h (1 : Matrix (Fin r) (Fin r) L) (by simp [htop])
  have h1 : (1:L) ∈ D := by
    change (1 : Matrix (Fin r) (Fin r) L).det ∈ D at hmem
    simpa using hmem
  have hp : 0 < finrank K D := finrank_pos_iff.mpr ⟨⟨1,h1⟩,0,fun e =>
    one_ne_zero (congrArg Subtype.val e)⟩
  omega
end Wild
