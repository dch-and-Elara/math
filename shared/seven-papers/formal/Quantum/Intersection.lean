import Quantum.Perp
import Quantum.Quadratic

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

namespace Quantum

variable {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
set_option linter.unusedSectionVars false

def DiagonalTraceless (W : Submodule ℂ (Sq I)) : Prop :=
  ∀ D ∈ W, (∀ i j, i ≠ j → D i j = 0) ∧ trace D = 0

private theorem diag_conn {W : Submodule ℂ (Sq I)} (hw : DiagonalTraceless W) :
    W ≤ perp (graphZero I) := fun _ h => mem_perp_graphZero_iff.mpr (hw _ h)

theorem diagonal_amplification_bound {W : Submodule ℂ (Sq I)} (hw : DiagonalTraceless W)
    {T : Sq (H × I)} (hT : Amplified W T) (hA : (1 + T).PosSemidef) :
    ‖1 + T‖ ≤ Fintype.card I := by
  let A : Sq (H × I) := 1 + T
  let B (i : I) := block A i i
  have hb (i : I) : B i = 1 + block T i i := by simp [B, A, block_add, block_one]
  have hsumT : ∑ i, block T i i = 0 := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.zero_apply]
    exact (hw _ (hT a b)).2
  have hsum : ∑ i, B i = (Fintype.card I : ℂ) • 1 := by
    simp [hb, Finset.sum_add_distrib, hsumT, Algebra.smul_def]
  have hblock (i : I) : B i ≤ (Fintype.card I : ℂ) • (1 : Sq H) := by
    rw [← hsum, Matrix.le_iff, ← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    exact posSemidef_sum _ fun j _ => block_psd hA j
  have he : A = blockDiagonal B := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases h : i = j
    · subst j
      simp [B, block]
    · rw [blockDiagonal_apply_ne _ _ _ h]
      have hh : T (a,i) (b,j) = 0 := (hw _ (hT a b)).1 i j h
      simp [A, h, hh]
  apply (op_le_iff (by positivity) hA).mpr
  rw [show (1 + T : Sq (H × I)) = A from rfl, he, ← blockDiagonal_scalar]
  exact blockDiagonal_le _ _ hblock

private noncomputable def realDiagonal (r : I → ℝ) : Sq I :=
  diagonal fun i => (r i : ℂ)

theorem diagonal_theta_lower {W : Submodule ℂ (Sq I)} (hbd : BddAbove (thetaValues (perp W)))
    (w : I → ℝ) (hw : realDiagonal w ∈ W) (hpos : ∀ i, 0 ≤ 1 + w i) (i : I) :
    1 + w i ≤ theta (perp W) := by
  let T : Sq (Fin 1 × I) := blockDiagonal fun i => (w i : ℂ) • 1
  have hD : Amplified (perp (perp W)) T := by
    rw [perp_perp]
    intro a b
    have h : a = b := Subsingleton.elim _ _
    subst b
    convert hw using 1
    ext i j
    by_cases he : i = j
    · subst j
      simp [slice, T, realDiagonal]
    · simp [slice, T, realDiagonal, he, blockDiagonal_apply_ne]
  have he : (1 + T : Sq (Fin 1 × I)) =
      blockDiagonal (fun i => ((1 + w i : ℝ) : ℂ) • (1 : Sq (Fin 1))) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases h : i = j
    · subst j
      simp [T, Subsingleton.elim a b]
    · simp [T, blockDiagonal_apply_ne, h]
  have hp : (1 + T).PosSemidef := by
    rw [he]
    exact blockDiagonal_psd _ fun i => PosSemidef.one.smul ((RCLike.ofReal_nonneg (K := ℂ)).mpr (hpos i))
  have hh : T.IsHermitian := by simpa using hp.isHermitian.sub isHermitian_one
  have hvalue : ‖1 + T‖ ∈ thetaValues (perp W) := ⟨0,T,hD,hh,hp,rfl⟩
  apply le_trans _ (le_csSup hbd hvalue)
  have h := diag_bound_of_norm hp ((0 : Fin 1),i)
  have hentry : ((1 + T : Sq (Fin 1 × I)) (0,i) (0,i)).re = 1 + w i := by rw [he]; simp
  rwa [hentry] at h

noncomputable def diagonalLine (r : I → ℝ) : Submodule ℂ (Sq I) := ℂ ∙ realDiagonal r

theorem diagonalLine_system (r : I → ℝ) (ht : ∑ i, r i = 0) :
    OperatorSystem (perp (diagonalLine r)) := by
  apply operatorSystem_perp
  · intro A hA
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hA
    have h : (∑ i : I, (r i : ℂ)) = 0 := by exact_mod_cast ht
    simp [realDiagonal, h]
  · intro A hA
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hA
    have he : (realDiagonal r)ᴴ = realDiagonal r := by
      simp [realDiagonal, diagonal_conjTranspose]
    rw [conjTranspose_smul, he]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem diagonalLine_uniform (r : I → ℝ) (a : ℝ) (ha : 0 < a) (p n : I)
    (hmax : r p = a) (hmin : r n = -a) (hr : ∀ i, |r i| ≤ a)
    {T : Sq (H × I)} (hT : Amplified (diagonalLine r) T) (hp : (1 + T).PosSemidef) :
    ‖1 + T‖ ≤ (2 : ℝ) := by
  have hx (b c : H) : ∃ z : ℂ, z • realDiagonal r = slice T b c :=
    Submodule.mem_span_singleton.mp (hT b c)
  choose z hz using hx
  let B : Sq H := fun b c => z b c
  let X (i : I) := (1 : Sq H) + (r i : ℂ) • B
  have hT' : T = blockDiagonal (fun i => (r i : ℂ) • B) := by
    ext ⟨b,i⟩ ⟨c,j⟩
    have he := congrFun (congrFun (hz b c) i) j
    by_cases hij : i = j
    · subst j
      rw [blockDiagonal_apply_eq]
      change T (b,i) (c,i) = (r i : ℂ) * z b c
      simpa [realDiagonal, slice, mul_comm] using he.symm
    · simpa [realDiagonal, slice, hij, blockDiagonal_apply_ne] using he.symm
  have he : (1 + T : Sq (H × I)) = blockDiagonal X := by
    rw [hT']
    ext ⟨b,i⟩ ⟨c,j⟩
    by_cases hij : i = j
    · subst j
      simp [X, Matrix.one_apply]
    · simp [X, hij, blockDiagonal_apply_ne]
  have hxps (i : I) : (X i).PosSemidef := by
    have h := block_psd hp i
    rw [he] at h
    have hh : block (blockDiagonal X) i i = X i := by ext b c; simp [block]
    rwa [hh] at h
  have hX (i : I) : X i ≤ (2 : ℂ) • (1 : Sq H) := by
    have hq (x : H → ℂ) : qform (X i) x ≤ (2 : ℝ) * qform 1 x := by
      have h₁ := qform_nonneg (hxps p) x
      have h₂ := qform_nonneg (hxps n) x
      simp only [X, qform_add, qform_smul, hmax, hmin] at h₁ h₂
      have habs : |a * qform B x| ≤ qform 1 x := abs_le.mpr ⟨by linarith, by linarith⟩
      have hb : r i * qform B x ≤ qform 1 x := calc
        _ ≤ |r i * qform B x| := le_abs_self _
        _ = |r i| * |qform B x| := abs_mul _ _
        _ ≤ a * |qform B x| := mul_le_mul_of_nonneg_right (hr i) (abs_nonneg _)
        _ = |a * qform B x| := by rw [abs_mul, abs_of_pos ha]
        _ ≤ _ := habs
      simp only [X, qform_add, qform_smul]
      linarith
    exact (op_le_iff (by norm_num) (hxps i)).mp (op_le_of_qform (by norm_num) (hxps i) hq)
  apply (op_le_iff (by norm_num) hp).mpr
  rw [he, ← blockDiagonal_scalar]
  exact blockDiagonal_le _ _ hX

theorem diagonalLine_theta (r : I → ℝ) (a : ℝ) (ha : 0 < a) (p n : I)
    (hmax : r p = a) (hmin : r n = -a) (hr : ∀ i, |r i| ≤ a) :
    theta (perp (diagonalLine r)) = 2 := by
  have hbound n' (T : Sq (Fin (n'+1) × I)) (hT : Amplified (perp (perp (diagonalLine r))) T)
      (_ : T.IsHermitian) (hA : (1+T).PosSemidef) : ‖1+T‖ ≤ (2:ℝ) := by
    rw [perp_perp] at hT
    exact diagonalLine_uniform r a ha p n hmax hmin hr hT hA
  apply le_antisymm (theta_le_of_bound hbound)
  have hmem : realDiagonal (fun i => r i / a) ∈ diagonalLine r := by
    apply Submodule.mem_span_singleton.mpr
    refine ⟨((a⁻¹ : ℝ) : ℂ), ?_⟩
    ext i j
    by_cases h : i = j
    · subst j
      simp [realDiagonal, div_eq_mul_inv, mul_comm]
    · simp [realDiagonal, h]
  have hp i : 0 ≤ 1 + r i / a := by
    have h := (abs_le.mp (hr i)).1
    linarith [(le_div_iff₀ ha).2 (show (-1 : ℝ) * a ≤ r i by linarith)]
  have h := diagonal_theta_lower (bound_values_of_bound hbound) _ hmem hp p
  rw [hmax, div_self ha.ne'] at h
  linarith

private noncomputable def extreme (k : ℕ) : ℝ := ((k : ℝ) + 2) / 2

private noncomputable def firstDiag (k : ℕ) : Fin (k + 3) → ℝ :=
  Fin.cases (extreme k) (Fin.cases (-extreme k) (Fin.cases (extreme k - 1) (fun _ => -1/2)))

private noncomputable def secondDiag (k : ℕ) : Fin (k + 3) → ℝ :=
  Fin.cases (extreme k) (Fin.cases (extreme k - 1) (Fin.cases (-extreme k) (fun _ => -1/2)))

private theorem first_sum (k : ℕ) : ∑ i, firstDiag k i = 0 := by
  simp [firstDiag, Fin.sum_univ_succ, extreme]
  ring

private theorem second_sum (k : ℕ) : ∑ i, secondDiag k i = 0 := by
  simp [secondDiag, Fin.sum_univ_succ, extreme]
  ring

private theorem first_abs (k : ℕ) (i : Fin (k+3)) : |firstDiag k i| ≤ extreme k := by
  have h : 1 ≤ extreme k := by unfold extreme; linarith [Nat.cast_nonneg (α := ℝ) k]
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => ?_))) i
  · simp [firstDiag, abs_of_nonneg (show 0 ≤ extreme k by linarith)]
  · change |-extreme k| ≤ extreme k
    rw [abs_neg, abs_of_nonneg (by linarith)]
  · change |extreme k - 1| ≤ extreme k
    rw [abs_of_nonneg (by linarith)]
    linarith
  · simp [firstDiag]
    linarith

private theorem second_abs (k : ℕ) (i : Fin (k+3)) : |secondDiag k i| ≤ extreme k := by
  have h : 1 ≤ extreme k := by unfold extreme; linarith [Nat.cast_nonneg (α := ℝ) k]
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => ?_))) i
  · simp [secondDiag, abs_of_nonneg (show 0 ≤ extreme k by linarith)]
  · change |extreme k - 1| ≤ extreme k
    rw [abs_of_nonneg (by linarith)]
    linarith
  · change |-extreme k| ≤ extreme k
    rw [abs_neg, abs_of_nonneg (by linarith)]
  · simp [secondDiag]
    linarith

private theorem diag_add (k : ℕ) (i : Fin (k+3)) :
    firstDiag k i + secondDiag k i = if i = 0 then (k : ℝ) + 2 else -1 := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => ?_))) i
  · simp [firstDiag, secondDiag, extreme]
  · change -extreme k + (extreme k - 1) = -1
    ring
  · change (extreme k - 1) + -extreme k = -1
    ring
  · simp [firstDiag, secondDiag]

private theorem diag_line_traceless (r : I → ℝ) (hr : ∑ i, r i = 0) :
    DiagonalTraceless (diagonalLine r) := by
  intro A hA
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hA
  have h : (∑ i : I, (r i : ℂ)) = 0 := by exact_mod_cast hr
  exact ⟨fun i j hij => by simp [realDiagonal, hij], by simp [realDiagonal, h]⟩

/-- The first of the two explicit hyperplanes of manuscript 112, in dimension k+3. -/
noncomputable def firstHyperplane (k : ℕ) := perp (diagonalLine (firstDiag k))

/-- The second of the two explicit hyperplanes of manuscript 112, in dimension k+3. -/
noncomputable def secondHyperplane (k : ℕ) := perp (diagonalLine (secondDiag k))

theorem intersection_exact (k : ℕ) :
    OperatorSystem (firstHyperplane k) ∧ OperatorSystem (secondHyperplane k) ∧
    theta (firstHyperplane k) = 2 ∧ theta (secondHyperplane k) = 2 ∧
    theta (firstHyperplane k ⊓ secondHyperplane k) = (k : ℝ) + 3 := by
  have hp : 0 < extreme k := by unfold extreme; positivity
  let W₁ := diagonalLine (firstDiag k)
  let W₂ := diagonalLine (secondDiag k)
  have hsystem₁ : OperatorSystem (firstHyperplane k) := diagonalLine_system _ (first_sum k)
  have hsystem₂ : OperatorSystem (secondHyperplane k) := diagonalLine_system _ (second_sum k)
  have ht₁ : theta (firstHyperplane k) = 2 :=
    diagonalLine_theta _ _ hp 0 1 (by rfl) (by rfl) (first_abs k)
  have ht₂ : theta (secondHyperplane k) = 2 :=
    diagonalLine_theta _ _ hp 0 2 (by rfl) (by rfl) (second_abs k)
  refine ⟨hsystem₁, hsystem₂, ht₁, ht₂, ?_⟩
  change theta (perp W₁ ⊓ perp W₂) = _
  rw [← perp_sup]
  have hd : DiagonalTraceless (W₁ ⊔ W₂) := by
    have h1 := diag_conn (diag_line_traceless _ (first_sum k))
    have h2 := diag_conn (diag_line_traceless _ (second_sum k))
    exact fun _ h => mem_perp_graphZero_iff.mp ((sup_le h1 h2) h)
  have hb n (T : Sq (Fin (n+1) × Fin (k+3))) (hT : Amplified (perp (perp (W₁ ⊔ W₂))) T)
      (_ : T.IsHermitian) (ha : (1+T).PosSemidef) : ‖1+T‖ ≤ (k : ℝ) + 3 := by
    rw [perp_perp] at hT
    simpa using diagonal_amplification_bound hd hT ha
  apply le_antisymm (theta_le_of_bound hb)
  let w (i : Fin (k+3)) := firstDiag k i + secondDiag k i
  have hw : realDiagonal w ∈ W₁ ⊔ W₂ := by
    have he : realDiagonal w = realDiagonal (firstDiag k) + realDiagonal (secondDiag k) := by
      simp [realDiagonal, w, diagonal_add]
    rw [he]
    exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton_self _,
      _,Submodule.mem_span_singleton_self _,rfl⟩
  have hpos (i : Fin (k+3)) : 0 ≤ 1 + w i := by
    rw [show w i = _ from diag_add k i]
    split <;> positivity
  have h := diagonal_theta_lower (bound_values_of_bound hb) w hw hpos 0
  rw [show w 0 = (k : ℝ) + 2 by simp [w, diag_add]] at h
  linarith

theorem intersection_violation (k : ℕ) (hk : 2 ≤ k) :
    theta (firstHyperplane k) * theta (secondHyperplane k) <
    theta (firstHyperplane k ⊓ secondHyperplane k) := by
  obtain ⟨_,_,h₁,h₂,h₃⟩ := intersection_exact k
  rw [h₁,h₂,h₃]
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem intersection_hyperplanes (k : ℕ) :
    ∃ X Y : Sq (Fin (k+3)), X ≠ 0 ∧ Y ≠ 0 ∧
      firstHyperplane k = perp (ℂ ∙ X) ∧ secondHyperplane k = perp (ℂ ∙ Y) := by
  refine ⟨realDiagonal (firstDiag k),realDiagonal (secondDiag k),?_,?_,rfl,rfl⟩
  · intro he
    have h := congrFun (congrFun he 0) 0
    have hp : 0 < extreme k := by unfold extreme; positivity
    have hz : extreme k = 0 := by simpa [realDiagonal, firstDiag] using h
    exact hp.ne' hz
  · intro he
    have h := congrFun (congrFun he 0) 0
    have hp : 0 < extreme k := by unfold extreme; positivity
    have hz : extreme k = 0 := by simpa [realDiagonal, secondDiag] using h
    exact hp.ne' hz

theorem intersection_in_every_dimension (d : ℕ) (hd : 5 ≤ d) :
    ∃ X Y : Sq (Fin d), X ≠ 0 ∧ Y ≠ 0 ∧
      let S := perp (ℂ ∙ X)
      let T := perp (ℂ ∙ Y)
      OperatorSystem S ∧ OperatorSystem T ∧ theta S = 2 ∧ theta T = 2 ∧
        theta (S ⊓ T) = (d : ℝ) ∧ theta S * theta T < theta (S ⊓ T) := by
  let k := d - 3
  have he : d = k + 3 := by omega
  have hk : 2 ≤ k := by omega
  rw [he]
  obtain ⟨X,Y,hX,hY,hS,hT⟩ := intersection_hyperplanes k
  refine ⟨X,Y,hX,hY,?_⟩
  dsimp only
  rw [← hS, ← hT]
  obtain ⟨hs,ht,h₁,h₂,h₃⟩ := intersection_exact k
  exact ⟨hs,ht,h₁,h₂,by simpa using h₃,intersection_violation k hk⟩

theorem intersection_ratio_unbounded (b : ℝ) : ∃ k ≥ 2,
    b < theta (firstHyperplane k ⊓ secondHyperplane k) /
      (theta (firstHyperplane k) * theta (secondHyperplane k)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4 * b)
  refine ⟨k + 2, by omega, ?_⟩
  obtain ⟨_,_,h₁,h₂,h₃⟩ := intersection_exact (k+2)
  rw [h₁,h₂,h₃, lt_div_iff₀ (by norm_num)]
  push_cast
  linarith

end Quantum

#print axioms Quantum.intersection_exact
#print axioms Quantum.intersection_in_every_dimension
#print axioms Quantum.intersection_ratio_unbounded
