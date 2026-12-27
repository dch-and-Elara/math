import Quantum.Family
import Quantum.Quadratic

open scoped BigOperators Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix
set_option linter.unusedSectionVars false

namespace Quantum

variable {d : ℕ} [NeZero d] {ε : ℝ}
variable {H : Type*} [Fintype H] [DecidableEq H]

private theorem column_tail (he : ε ≠ 0) {j : Fin d} (hj : j ≠ 0) (k : Fin d) :
    columns ε j k = if k = j then (ε : ℂ) * scale ε else 0 := by
  rw [columns_apply he]
  by_cases hk : k = 0
  · subst k
    simp [hj, Ne.symm hj]
  · simp [hk, hj, eq_comm]

private theorem entry_tail (he : ε ≠ 0) (z : Fin d → ℂ) (i j : Fin d) (hj : j ≠ 0) :
    (columns ε * diagonal z * (columns ε)ᴴ : Sq (Fin d)) i j =
      columns ε i j * z j * ((ε : ℂ) * scale ε) := by
  rw [congr_apply, Finset.sum_eq_single j]
  · simp [column_tail he hj, scale_conj]
  · intro k _ hk
    simp [column_tail he hj, hk]
  · simp

private theorem near_entries (he : ε ≠ 0) {A : Sq (Fin d)}
    (hA : A ∈ perp (graphNear d ε)) {j : Fin d} (hj : j ≠ 0) :
    A j j = (ε : ℂ) * A 0 j ∧ A j 0 = A 0 j ∧
    ∀ i : Fin d, i ≠ 0 → i ≠ j → A i j = 0 := by
  obtain ⟨z,_,rfl⟩ := (near_perp_iff he).mp hA
  have h0 : columns ε 0 j = scale ε := by simp [columns_apply he, hj]
  refine ⟨?_, ?_, ?_⟩
  · rw [entry_tail he z j j hj, entry_tail he z 0 j hj, h0, column_tail he hj, ite_eq_left rfl]
    ring
  · rw [entry_tail he z 0 j hj, h0, congr_apply, Finset.sum_eq_single j]
    · simp [column_tail he hj, h0, scale_conj]
      ring
    · intro k _ hk
      simp [column_tail he hj, hk]
    · simp
  · intro i hi hij
    simp [entry_tail he z i j hj, column_tail he hi, Ne.symm hij]

private theorem near_trace_blocks (he : ε ≠ 0) {T : Sq (H × Fin d)}
    (hT : Amplified (perp (graphNear d ε)) T) : ∑ j, block T j j = 0 := by
  ext a b
  simp only [Matrix.sum_apply, block, Matrix.zero_apply]
  exact near_trace_zero he (hT a b)

private theorem near_diag_tail (he : ε ≠ 0) {T : Sq (H × Fin d)}
    (hT : Amplified (perp (graphNear d ε)) T) {j : Fin d} (hj : j ≠ 0) :
    block T j j = (ε : ℂ) • block T 0 j := by
  ext a b
  exact (near_entries he (hT a b) hj).1

private theorem near_off (he : ε ≠ 0) {T : Sq (H × Fin d)}
    (hT : Amplified (perp (graphNear d ε)) T) {j : Fin d} (hj : j ≠ 0) :
    block T j 0 = block T 0 j ∧
    ∀ i : Fin d, i ≠ 0 → i ≠ j → block T i j = 0 := by
  constructor
  · ext a b
    exact (near_entries he (hT a b) hj).2.1
  · intro i hi hij
    ext a b
    exact (near_entries he (hT a b) hj).2.2 i hi hij

private theorem identity_off {i j : Fin d} (h : i ≠ j) :
    block (1 : Sq (H × Fin d)) i j = 0 := by
  ext a b
  simp [block, h]

private theorem dominate_by_diagonal {A : Sq (H × Fin d)} (ha : A.PosSemidef)
    (hz : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → block A i j = 0) :
    A ≤ blockDiagonal (fun j => block A j j) + blockDiagonal (fun j => block A j j) := by
  let J : Sq (H × Fin d) := diagonal (fun a => if a.2 = 0 then 1 else -1)
  have hJ : Jᴴ = J := by
    rw [show J = diagonal _ from rfl, diagonal_conjTranspose]
    congr 1
    funext a
    by_cases h : a.2 = 0 <;> simp [h]
  have hp := ha.conjTranspose_mul_mul_same J
  rw [hJ] at hp
  have he : A + J * A * J =
      blockDiagonal (fun j => block A j j) + blockDiagonal (fun j => block A j j) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp only [J, Matrix.add_apply, mul_diagonal, diagonal_mul, blockDiagonal_apply', block]
    by_cases hij : i = j
    · subst j
      by_cases h : i = 0 <;> simp [h]
    · by_cases hi : i = 0
      · have hj : j ≠ 0 := fun eq => hij (hi.trans eq.symm)
        simp [hi, hj, Ne.symm hj]
      · by_cases hj : j = 0
        · simp [hi, hj]
        · have hz' : A (a,i) (b,j) = 0 := congrFun (congrFun (hz i j hi hj hij) a) b
          simp [hij, hi, hj, hz']
  rw [← he]
  exact le_add_of_nonneg_right hp.nonneg

theorem near_amplification_bound (he : 0 < ε) (hdim : 2 ≤ d)
    (hsmall : ε * (d : ℝ) * ((d : ℝ) - 1) ≤ 1/4)
    (T : Sq (H × Fin d)) (hT : Amplified (perp (graphNear d ε)) T)
    (ha : (1 + T).PosSemidef) : ‖1 + T‖ ≤ (5/2 : ℝ) := by
  let A := (1 + T : Sq (H × Fin d))
  let B (j : Fin d) := block A j j
  have hB j : (B j).PosSemidef := block_psd ha j
  have hb j : B j = 1 + block T j j := by simp [B, A, block_add, block_one]
  have hsum : ∑ j, B j = (d : ℂ) • 1 := by
    simp [hb, Finset.sum_add_distrib, near_trace_blocks he.ne' hT, Algebra.smul_def]
  have hd (x : H → ℂ) : ∑ j, qform (B j) x = d * qform 1 x := by
    rw [← qform_sum, hsum]
    exact_mod_cast (qform_smul (d : ℝ) (1 : Sq H) x)
  have hqd (x : H → ℂ) (j : Fin d) : qform (B j) x ≤ d * qform 1 x := by
    rw [← hd]
    exact Finset.single_le_sum (fun i _ => qform_nonneg (hB i) x) (Finset.mem_univ j)
  have hc' (j : Fin d) (hj : j ≠ 0) :
      block A 0 j = block T 0 j ∧ block A j 0 = block T 0 j := by
    simp [A, block_add, identity_off hj, identity_off (Ne.symm hj), (near_off he.ne' hT hj).1]
  have hc (x : H → ℂ) (j : Fin d) (hj : j ≠ 0) :
      |qform (block T 0 j) x| ≤ d * qform 1 x := by
    obtain ⟨h₁,h₂⟩ := hc' j hj
    have h := qform_signed_pair ha (h₁.trans h₂.symm) x
    rw [h₁] at h
    linarith [hqd x 0, hqd x j]
  have hn (x : H → ℂ) : 0 ≤ qform (1 : Sq H) x := qform_nonneg PosSemidef.one x
  have ht (x : H → ℂ) (j : Fin d) (hj : j ≠ 0) :
      |qform (block T j j) x| ≤ (ε * d) * qform 1 x := by
    rw [near_diag_tail he.ne' hT hj, qform_smul, abs_mul, abs_of_pos he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc x j hj) he.le
  have hsumT (x : H → ℂ) : ∑ j, qform (block T j j) x = 0 := by
    rw [← qform_sum, near_trace_blocks he.ne' hT]
    simp [qform]
  have hf (x : H → ℂ) : |qform (block T 0 0) x| ≤ (1/4 : ℝ) * qform 1 x := by
    classical
    have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin d))
      (fun j => qform (block T j j) x) (Finset.mem_univ 0)
    rw [hsumT] at hsplit
    rw [show qform (block T 0 0) x = -(∑ j ∈ Finset.univ.erase 0, qform (block T j j) x)
        by linarith, abs_neg]
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase 0, |qform (block T j j) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin d)).erase 0, (ε * d) * qform 1 x :=
        Finset.sum_le_sum fun j hj => ht x j (Finset.ne_of_mem_erase hj)
      _ = (ε * d * ((d : ℝ) - 1)) * qform 1 x := by
        simp [Finset.card_erase_of_mem, Fintype.card_fin, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (hn x)
  have hdt : (ε * d : ℝ) ≤ 1/4 := by
    have hnonneg : (0 : ℝ) ≤ ε * d := by positivity
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hdim
    calc
      _ = ε * d * 1 := by ring
      _ ≤ ε * d * ((d : ℝ) - 1) := mul_le_mul_of_nonneg_left (by linarith) hnonneg
      _ ≤ _ := hsmall
  have hBbound (j : Fin d) : B j ≤ ((5/4 : ℝ) : ℂ) • (1 : Sq H) := by
    apply (op_le_iff (by norm_num) (hB j)).mp
    apply op_le_of_qform (by norm_num) (hB j)
    intro x
    have hh : |qform (block T j j) x| ≤ (1/4 : ℝ) * qform 1 x := by
      by_cases hj : j = 0
      · simpa [hj] using hf x
      · exact (ht x j hj).trans (mul_le_mul_of_nonneg_right hdt (hn x))
    rw [hb, qform_add]
    linarith [(le_abs_self _).trans hh]
  have hdiag := blockDiagonal_le B (fun _ => ((5/4 : ℝ) : ℂ) • (1 : Sq H)) hBbound
  rw [blockDiagonal_scalar] at hdiag
  apply (op_le_iff (by norm_num) ha).mpr
  apply (dominate_by_diagonal ha ?_).trans
  · have hh := add_le_add hdiag hdiag
    convert hh using 1
    rw [← add_smul]
    norm_num
  · intro i j hi hj hij
    simp [block_add, identity_off hij, (near_off he.ne' hT hj).2 i hi hij]

theorem near_theta_le (he : 0 < ε) (hd : 3 ≤ d)
    (hsmall : ε ≤ 1 / (4 * (d : ℝ) * ((d : ℝ) - 1))) :
    theta (graphNear d ε) ≤ (5/2 : ℝ) := by
  have hpos : 0 < 4 * (d : ℝ) * ((d : ℝ) - 1) := by
    have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact mul_pos (by linarith) (by linarith)
  have hm := (le_div_iff₀ hpos).mp hsmall
  have heq : ε * (4 * (d : ℝ) * (d - 1)) = 4 * (ε * d * (d - 1)) := by ring
  rw [heq] at hm
  apply theta_le_of_bound
  intro n T hT _ ha
  exact near_amplification_bound (d := d) he (by omega) (by linarith only [hm]) T hT ha

end Quantum

#print axioms Quantum.near_theta_le
