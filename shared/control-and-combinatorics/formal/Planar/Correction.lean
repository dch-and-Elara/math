import Planar.PairCorrection
import Mathlib.Data.Fintype.BigOperators

namespace Journal.Planar

open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {I n : Type*} [Fintype I] [LinearOrder I] [Fintype n] [DecidableEq n]

private def blockIndex (i j a : I) (v : n) : Option (n ⊕ n) :=
  if a = i then some (.inl v) else if a = j then some (.inr v) else none

private noncomputable def embedFactor (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) (i j : I) :
    Matrix (n ⊕ n) (I × n) ℂ :=
  Matrix.of fun u (a, v) => (blockIndex i j a v).elim 0 (CFC.sqrt M u)

private noncomputable def embedPair (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) (i j : I) :
    Matrix (I × n) (I × n) ℂ :=
  (embedFactor M i j)ᴴ * embedFactor M i j

omit [Fintype I] in
private theorem embedPair_psd (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) (i j : I) :
    (embedPair M i j).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _

omit [Fintype I] in
private theorem embedPair_apply {M : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hM : M.PosSemidef)
    (i j a b : I) (x y : n) :
    embedPair M i j (a, x) (b, y) =
      match blockIndex i j a x, blockIndex i j b y with
      | some u, some v => M u v
      | _, _ => 0 := by
  have hprod : (CFC.sqrt M)ᴴ * CFC.sqrt M = M := by
    rw [(CFC.sqrt_nonneg M).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self _ hM.nonneg]
  cases ha : blockIndex i j a x <;> cases hb : blockIndex i j b y
  all_goals
    simp only [embedPair, Matrix.mul_apply, Matrix.conjTranspose_apply, embedFactor,
      Matrix.of_apply, ha, hb, Option.elim, star_zero, zero_mul, mul_zero, Finset.sum_const_zero]
  exact congrArg (fun A : Matrix (n ⊕ n) (n ⊕ n) ℂ => A _ _) hprod

omit [Fintype I] in
private theorem embedPair_offdiag {M : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hM : M.PosSemidef)
    (i j a b : I) (hab : a ≠ b) (x y : n) :
    embedPair M i j (a, x) (b, y) =
      if a = i ∧ b = j then M (.inl x) (.inr y)
      else if a = j ∧ b = i then M (.inr x) (.inl y) else 0 := by
  rw [embedPair_apply hM]
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
    by_cases hbj : b = j <;> simp_all [blockIndex]

private theorem embedPair_trace {M : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hM : M.PosSemidef)
    {i j : I} (hij : i ≠ j) : (embedPair M i j).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]
  calc
    _ = ∑ a : I, ((if a = i then (∑ v : n, M (.inl v) (.inl v)) else 0) +
        (if a = j then (∑ v : n, M (.inr v) (.inr v)) else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [embedPair_apply hM, blockIndex]
      by_cases hai : a = i <;> by_cases haj : a = j <;> simp_all
    _ = _ := by simp [Finset.sum_add_distrib]

variable (conflict : I → I → Prop)

private noncomputable def correctionTerm (U : I → Matrix n n ℂ) (p : I × I) :
    Matrix (I × n) (I × n) ℂ := by
  classical
  exact if p.1 < p.2 ∧ conflict p.1 p.2 then
    embedPair (pairCorrection ((U p.1)ᴴ * U p.2)) p.1 p.2 else 0

/-- The correction is a finite sum of embedded positive two-block corrections.
One term is used for each unordered conflict. -/
noncomputable def gramCorrection (U : I → Matrix n n ℂ) : Matrix (I × n) (I × n) ℂ :=
  ∑ p : I × I, correctionTerm conflict U p

theorem gramCorrection_posSemidef (U : I → Matrix n n ℂ) :
    (gramCorrection conflict U).PosSemidef := by
  classical
  apply Matrix.posSemidef_sum
  intro p _
  unfold correctionTerm
  split
  · exact embedPair_psd _ _ _
  · exact Matrix.PosSemidef.zero

private theorem gramCorrection_cancel_of_lt (U : I → Matrix n n ℂ) {i j : I}
    (hij : i < j) (hc : conflict i j) :
    (gramCorrection conflict U).submatrix (i, ·) (j, ·) = -((U i)ᴴ * U j) := by
  classical
  ext x y
  simp only [gramCorrection, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single (i, j)]
  · rw [correctionTerm, ite_eq_left ⟨hij, hc⟩]
    simp [embedPair_offdiag (pairCorrection_posSemidef _) _ _ _ _ hij.ne,
      pairCorrection_offdiag]
  · rintro ⟨a, b⟩ _ hn
    unfold correctionTerm
    split
    · rename_i h
      rw [embedPair_offdiag (pairCorrection_posSemidef _) _ _ _ _ hij.ne]
      have h₁ : ¬(i = a ∧ j = b) := fun h' => hn (Prod.ext h'.1.symm h'.2.symm)
      have h₂ : ¬(i = b ∧ j = a) := fun h' => by
        obtain ⟨rfl, rfl⟩ := h'
        exact (not_lt_of_gt hij) h.1
      simp [h₁, h₂]
    · rfl
  · simp

theorem gramCorrection_cancel (hs : ∀ i j, conflict i j ↔ conflict j i)
    (U : I → Matrix n n ℂ) (i j : I) (hij : i ≠ j) (hc : conflict i j) :
    (gramCorrection conflict U).submatrix (i, ·) (j, ·) = -((U i)ᴴ * U j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact gramCorrection_cancel_of_lt conflict U h hc
  · have hrev := gramCorrection_cancel_of_lt conflict U h ((hs _ _).mp hc)
    calc
      _ = ((gramCorrection conflict U).submatrix (j, ·) (i, ·))ᴴ := by
        rw [Matrix.conjTranspose_submatrix, (gramCorrection_posSemidef conflict U).isHermitian.eq]
      _ = _ := by
        rw [hrev, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]

/-- Sum over ordered conflicts, with no dimension-dependent factor. -/
noncomputable def orderedOverlap {J : Type*} [Fintype J]
    (rel : J → J → Prop) (U : J → Matrix n n ℂ) : ℝ := by
  classical
  exact ∑ p : J × J, if p.1 ≠ p.2 ∧ rel p.1 p.2 then traceNorm ((U p.1)ᴴ * U p.2) else 0

theorem orderedOverlap_nonneg {J : Type*} [Fintype J] (rel : J → J → Prop)
    (U : J → Matrix n n ℂ) : 0 ≤ orderedOverlap rel U := by
  classical
  apply Finset.sum_nonneg
  intro p _
  split
  · exact traceNorm_nonneg _
  · exact le_rfl

theorem gramCorrection_trace (hs : ∀ i j, conflict i j ↔ conflict j i)
    (U : I → Matrix n n ℂ) :
    (gramCorrection conflict U).trace.re = orderedOverlap conflict U := by
  classical
  let f (p : I × I) := traceNorm ((U p.1)ᴴ * U p.2)
  let g (p : I × I) := if p.1 < p.2 ∧ conflict p.1 p.2 then f p else 0
  let g' (p : I × I) := if p.2 < p.1 ∧ conflict p.1 p.2 then f p else 0
  rw [gramCorrection, Matrix.trace_sum]
  change Complex.reAddGroupHom _ = _
  rw [map_sum]
  calc
    _ = ∑ p : I × I, (g p + g' p.swap) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : p.1 < p.2 ∧ conflict p.1 p.2
      · have h' : p.1 < p.2 ∧ conflict p.2 p.1 := ⟨h.1, (hs _ _).mp h.2⟩
        change (correctionTerm conflict U p).trace.re = _
        rw [correctionTerm, ite_eq_left h,
          embedPair_trace (pairCorrection_posSemidef _) h.1.ne, trace_pairCorrection]
        simp [g, g', h, h', f, Matrix.conjTranspose_mul]
      · have h' : ¬(p.1 < p.2 ∧ conflict p.2 p.1) := fun h' => h ⟨h'.1, (hs _ _).mpr h'.2⟩
        change (correctionTerm conflict U p).trace.re = _
        simp [correctionTerm, g, g', h, h']
    _ = ∑ p : I × I, (g p + g' p) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      exact congrArg _ ((Equiv.prodComm I I).sum_comp g')
    _ = _ := by
      apply Finset.sum_congr rfl
      rintro ⟨i, j⟩ _
      rcases lt_trichotomy i j with h | rfl | h
      · by_cases hc : conflict i j <;> simp [g, g', f, h, h.ne, not_lt_of_gt h, hc]
      · simp [g, g']
      · by_cases hc : conflict i j <;> simp [g, g', f, h, h.ne.symm, not_lt_of_gt h, hc]

#print axioms Journal.Planar.gramCorrection_cancel
#print axioms Journal.Planar.gramCorrection_trace

end Journal.Planar
