import Quantum.Model
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Matrix.Block

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix
set_option linter.unusedSectionVars false

namespace Quantum

variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [Fintype H] [DecidableEq H]

/-- Fixing the auxiliary indices extracts an input-space coefficient. -/
def slice (T : Sq (H × ι)) (a b : H) : Sq ι := fun i j => T (a,i) (b,j)

/-- Fixing the input indices extracts one auxiliary-space block. -/
def block (T : Sq (H × ι)) (i j : ι) : Sq H := fun a b => T (a,i) (b,j)

/-- Membership in the amplified perpendicular, expressed using auxiliary matrix units. -/
def Amplified (W : Submodule ℂ (Sq ι)) (T : Sq (H × ι)) : Prop :=
  ∀ a b, slice T a b ∈ W

/-- The usual tensor subspace, in the order auxiliary space × input space. -/
def amplifiedSpan (W : Submodule ℂ (Sq ι)) : Submodule ℂ (Sq (H × ι)) :=
  Submodule.span ℂ (Set.range fun p : Sq H × W =>
    (fun i j => p.1 i.1 j.1 * (p.2 : Sq ι) i.2 j.2))

theorem amplified_iff_span {W : Submodule ℂ (Sq ι)} {T : Sq (H × ι)} :
    Amplified W T ↔ T ∈ amplifiedSpan W := by
  constructor
  · intro h
    let term (a b : H) : Sq (H × ι) := fun i j =>
      single a b (1 : ℂ) i.1 j.1 * slice T a b i.2 j.2
    have he : T = ∑ a, ∑ b, term a b := by
      ext ⟨a,i⟩ ⟨b,j⟩
      have hh (c : H) : (∑ k, term c k (a,i) (b,j)) =
          if c = a then T (a,i) (b,j) else 0 := by
        rw [Finset.sum_eq_single b]
        · by_cases hc : c = a <;> simp [term, Matrix.single_apply, slice, hc]
        · intro k _ hk
          simp [term, Matrix.single_apply, hk]
        · simp
      simp only [Matrix.sum_apply, hh]
      rw [Finset.sum_eq_single a]
      · rw [ite_eq_left rfl]
      · intro c _ hc
        rw [ite_eq_right hc]
      · exact fun ha => (ha (Finset.mem_univ a)).elim
    rw [he]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.subset_span ⟨(single a b 1,⟨slice T a b,h a b⟩),rfl⟩
  · intro h a b
    induction h using Submodule.span_induction with
    | mem A ha =>
      obtain ⟨⟨B,D⟩,rfl⟩ := ha
      exact W.smul_mem (B a b) D.property
    | zero => exact W.zero_mem
    | add A B _ _ ha hb => exact W.add_mem ha hb
    | smul c A _ ha => exact W.smul_mem c ha

/-- Definition 5, equation (7), over all nonzero finite auxiliary dimensions. -/
def thetaValues (S : Submodule ℂ (Sq ι)) : Set ℝ :=
  {r | ∃ (h : ℕ) (T : Sq (Fin (h + 1) × ι)),
    Amplified (perp S) T ∧ T.IsHermitian ∧ (1 + T).PosSemidef ∧ r = ‖(1 + T)‖}

noncomputable def theta (S : Submodule ℂ (Sq ι)) : ℝ := sSup (thetaValues S)

theorem thetaValues_nonempty (S : Submodule ℂ (Sq ι)) : (thetaValues S).Nonempty := by
  refine ⟨‖(1 : Sq (Fin 1 × ι))‖, 0, 0, ?_, isHermitian_zero, by simpa using
    (PosSemidef.one : (1 : Sq (Fin 1 × ι)).PosSemidef), by simp⟩
  intro a b
  exact (perp S).zero_mem

theorem theta_le_of_bound {S : Submodule ℂ (Sq ι)} {r : ℝ}
    (h : ∀ n (T : Sq (Fin (n + 1) × ι)), Amplified (perp S) T →
      T.IsHermitian → (1 + T).PosSemidef → ‖1 + T‖ ≤ r) : theta S ≤ r := by
  apply csSup_le (thetaValues_nonempty S)
  rintro _ ⟨n,T,hT,hherm,hpsd,rfl⟩
  exact h n T hT hherm hpsd

theorem bound_values_of_bound {S : Submodule ℂ (Sq ι)} {r : ℝ}
    (h : ∀ n (T : Sq (Fin (n + 1) × ι)), Amplified (perp S) T →
      T.IsHermitian → (1 + T).PosSemidef → ‖1 + T‖ ≤ r) : BddAbove (thetaValues S) := by
  refine ⟨r, ?_⟩
  rintro _ ⟨n,T,hT,hherm,hpsd,rfl⟩
  exact h n T hT hherm hpsd

theorem op_le_iff {A : Sq ι} {r : ℝ} (hr : 0 ≤ r) (hA : A.PosSemidef) :
    ‖A‖ ≤ r ↔ A ≤ (r : ℂ) • (1 : Sq ι) := by
  simpa [Algebra.algebraMap_eq_smul_one] using
    CStarAlgebra.norm_le_iff_le_algebraMap A hr hA.nonneg

theorem block_psd {A : Sq (H × ι)} (hA : A.PosSemidef) (i : ι) :
    (block A i i).PosSemidef := hA.submatrix (fun a => (a, i))

theorem block_one (i : ι) : block (1 : Sq (H × ι)) i i = 1 := by
  ext a b
  simp [block, Matrix.one_apply]

theorem blockDiagonal_psd (B : ι → Sq H) (hB : ∀ i, (B i).PosSemidef) :
    (blockDiagonal B).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext ⟨a,i⟩ ⟨b,j⟩
    by_cases h : i = j
    · subst j
      simpa [Matrix.conjTranspose_apply] using (hB i).isHermitian.apply a b
    · simp [Matrix.conjTranspose_apply, blockDiagonal_apply_ne, h, Ne.symm h]
  · intro x
    have hmul (a : H) (i : ι) :
        (blockDiagonal B *ᵥ x) (a,i) = (B i *ᵥ fun b => x (b,i)) a := by
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply',
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [dotProduct, Fintype.sum_prod_type, hmul]
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg fun i _ => (hB i).dotProduct_mulVec_nonneg (fun a => x (a,i))

theorem blockDiagonal_le (A B : ι → Sq H) (h : ∀ i, A i ≤ B i) :
    blockDiagonal A ≤ blockDiagonal B := by
  rw [Matrix.le_iff]
  have he : blockDiagonal B - blockDiagonal A = blockDiagonal (fun i => B i - A i) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hij : i = j
    · subst j
      simp
    · simp [blockDiagonal_apply_ne, hij]
  rw [he]
  exact blockDiagonal_psd _ h

theorem blockDiagonal_scalar (r : ℂ) :
    blockDiagonal (fun _ : ι => r • (1 : Sq H)) = r • (1 : Sq (H × ι)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : i = j <;> simp [blockDiagonal_apply', Matrix.one_apply, h]

theorem block_add (A B : Sq (H × ι)) (i j : ι) :
    block (A + B) i j = block A i j + block B i j := rfl

theorem one_eq_blockDiagonal : (1 : Sq (H × ι)) = blockDiagonal (fun _ : ι => (1 : Sq H)) := by
  simpa using (blockDiagonal_scalar (ι := ι) (H := H) 1).symm

end Quantum
