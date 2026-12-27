import Network.FormatCurveEval
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

namespace Network

open Set Finset Polynomial
open scoped _root_.Topology

private noncomputable def formatExpPoly {I : Type*} (A : Finset I)
    (p : I → ℝ[X]) (a : I → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ A, (p i).eval x * Real.exp (a i*x)

private theorem format_expPoly_analytic {I : Type*} (A : Finset I) (p : I → ℝ[X])
    (a : I → ℝ) (x : ℝ) : AnalyticAt ℝ (formatExpPoly A p a) x := by
  have h : formatExpPoly A p a = ∑ i ∈ A, (fun x => (p i).eval x * Real.exp (a i*x)) := by
    funext x
    simp only [formatExpPoly, Finset.sum_apply]
  rw [h]
  apply Finset.analyticAt_sum
  intro i _
  exact ((AnalyticOnNhd.eval_polynomial (p i)) x (mem_univ x)).mul
    (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id))

private theorem format_expPoly_deriv {I : Type*} (A : Finset I) (p : I → ℝ[X])
    (a : I → ℝ) (x : ℝ) :
    HasDerivAt (formatExpPoly A p a)
      (formatExpPoly A (fun i => (p i).derivative + C (a i) * p i) a x) x := by
  apply (HasDerivAt.fun_sum (fun i (_ : i ∈ A) =>
    ((p i).hasDerivAt x).mul (((hasDerivAt_id x).const_mul (a i)).exp))).congr_deriv
  apply Finset.sum_congr rfl
  intro i _
  simp only [id_eq, mul_one, eval_add, eval_mul, eval_C]
  ring

/-- Distinct roots of a nonzero exponential polynomial on a compact
    interval. One normalized derivative reduces the total degree budget
    even when it removes more than one term. -/
theorem format_exp_polynomial_root_count {I : Type*} (A : Finset I) (p : I → ℝ[X])
    (a : I → ℝ) (hne : A.Nonempty) (hp : ∀ i ∈ A, p i ≠ 0) (ha : Set.InjOn a A)
    (l u : ℝ) :
    (Icc l u ∩ {x | formatExpPoly A p a x = 0}).ncard ≤ ∑ i ∈ A, ((p i).natDegree+1) - 1 := by
  classical
  let weight (A : Finset I) (p : I → ℝ[X]) := ∑ i ∈ A, ((p i).natDegree+1)
  suffices h : ∀ N (A : Finset I) (p : I → ℝ[X]) (a : I → ℝ), weight A p = N →
      A.Nonempty → (∀ i ∈ A, p i ≠ 0) → Set.InjOn a A →
      (Icc l u ∩ {x | formatExpPoly A p a x = 0}).ncard ≤ N-1 from
    h (weight A p) A p a rfl hne hp ha
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A p a hN hne hp ha
    obtain ⟨j,hj⟩ := hne
    let e (i : I) := a i-a j
    let q (i : I) := (p i).derivative + C (e i) * p i
    let B := A.filter fun i => q i ≠ 0
    let f := formatExpPoly A p e
    let g := formatExpPoly B q e
    have he : Set.InjOn e A := by
      intro i hi k hk h
      apply ha hi hk
      dsimp only [e] at h
      linarith
    have heval (x : ℝ) : f x = Real.exp (-(a j*x)) * formatExpPoly A p a x := by
      dsimp only [f, formatExpPoly, e]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [show (a k-a j)*x = -(a j*x)+a k*x by ring, Real.exp_add]
      ring
    have hzero : {x | formatExpPoly A p a x = 0} = {x | f x = 0} := by
      ext x
      simp only [mem_ofPred_eq, heval, mul_eq_zero, Real.exp_ne_zero, false_or]
    rw [hzero]
    have hfne : ∃ x, f x ≠ 0 := format_exp_polynomial_nonzero A ⟨j,hj⟩ p e hp he
    have hder (x : ℝ) : HasDerivAt f (g x) x := by
      apply (format_expPoly_deriv A p e x).congr_deriv
      dsimp only [g, formatExpPoly, B, q]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with h
      · rfl
      · simp [not_ne_iff.mp h]
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
    by_cases hB : B.Nonempty
    · have hle (i : I) (hi : i ∈ A) : (if q i ≠ 0 then (q i).natDegree+1 else 0) ≤ (p i).natDegree+1 := by
        split_ifs
        · exact Nat.succ_le_succ ((natDegree_add_le _ _).trans
            (max_le ((natDegree_derivative_le _).trans (Nat.sub_le _ _)) (natDegree_C_mul_le _ _)))
        · exact Nat.zero_le _
      have hjq : q j = (p j).derivative := by simp [q,e]
      have hjlt : (if q j ≠ 0 then (q j).natDegree+1 else 0) < (p j).natDegree+1 := by
        split_ifs with h
        · rw [hjq]
          apply Nat.succ_lt_succ
          apply natDegree_derivative_lt
          intro hd
          apply h
          rw [hjq, eq_C_of_natDegree_eq_zero hd, derivative_C]
        · exact Nat.succ_pos _
      have hlt : weight B q < N := by
        rw [← hN]
        dsimp only [weight, B]
        rw [Finset.sum_filter]
        exact Finset.sum_lt_sum hle ⟨j,hj,hjlt⟩
      have hq (i : I) (hi : i ∈ B) : q i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hei : Set.InjOn e B := he.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      have hgn := ih (weight B q) hlt B q e rfl hB hq hei
      let F := Icc l u ∩ {x | f x = 0}
      let H := Icc l u ∩ {x | g x = 0}
      have hfF : F.Finite := format_analytic_finite_zeros (format_expPoly_analytic A p e) hfne isCompact_Icc
      have hgF : H.Finite := format_analytic_finite_zeros (format_expPoly_analytic B q e)
        (format_exp_polynomial_nonzero B hB q e hq hei) isCompact_Icc
      have hRolle : hfF.toFinset.card ≤ (hgF.toFinset \ hfF.toFinset).card + 1 := by
        apply Finset.card_le_sdiff_of_interleaved
        intro x hx y hy hxy hgap
        have hx' : x ∈ F := hfF.mem_toFinset.mp hx
        have hy' : y ∈ F := hfF.mem_toFinset.mp hy
        obtain ⟨z,hz,hgz⟩ := exists_hasDerivAt_eq_zero hxy hfc.continuousOn
          (hx'.2.trans hy'.2.symm) (fun t _ => hder t)
        exact ⟨z,hgF.mem_toFinset.mpr ⟨⟨hx'.1.1.trans hz.1.le,hz.2.le.trans hy'.1.2⟩,hgz⟩,hz⟩
      have hcards := (Finset.card_le_card (Finset.sdiff_subset : hgF.toFinset \ hfF.toFinset ⊆ hgF.toFinset))
      rw [Set.ncard_eq_toFinset_card H hgF] at hgn
      rw [Set.ncard_eq_toFinset_card F hfF]
      have hW : 0 < weight B q := Finset.sum_pos (fun i _ => Nat.succ_pos _) hB
      omega
    · have hg : ∀ x, g x = 0 := by simp [g, formatExpPoly, Finset.not_nonempty_iff_eq_empty.mp hB]
      have hconst (x y : ℝ) : f x = f y := by
        have h (z : ℝ) (hz : z ∈ Icc (min x y) (max x y)) :=
          constant_of_has_deriv_right_zero hfc.continuousOn (fun t _ =>
            (hg t ▸ hder t).hasDerivWithinAt) z hz
        exact (h x ⟨min_le_left _ _, le_max_left _ _⟩).trans (h y ⟨min_le_right _ _, le_max_right _ _⟩).symm
      obtain ⟨x,hx⟩ := hfne
      have hno : (Icc l u ∩ {y | f y = 0}) = ∅ := eq_empty_iff_forall_notMem.mpr
        fun y hy => hx ((hconst x y).trans hy.2)
      simp [hno]

#print axioms Network.format_exp_polynomial_root_count

section Curve

open MvPolynomial

variable {m : ℕ}

private theorem format_option_right_monomial (k : Option (Fin m) →₀ ℕ) (r : ℝ) :
    optionEquivRight ℝ (Fin m) (MvPolynomial.monomial k r) =
      MvPolynomial.monomial k.some (Polynomial.monomial (k none) r) := by
  rw [optionEquivRight_apply, MvPolynomial.aeval_monomial, Finsupp.prod_option_index]
  · rw [MvPolynomial.monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [MvPolynomial.algebraMap_apply, Polynomial.algebraMap_eq, Option.elim_none,
      Option.elim_some, map_mul, map_pow, mul_assoc]
  · simp
  · intros; rw [pow_add]

private theorem format_option_right_coeff (p : MvPolynomial (Option (Fin m)) ℝ)
    (k : Option (Fin m) →₀ ℕ) :
    ((optionEquivRight ℝ (Fin m) p).coeff k.some).coeff (k none) = p.coeff k := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial j r =>
    rw [format_option_right_monomial]
    by_cases hj : k = j
    · simp [hj]
    · by_cases hs : k.some = j.some
      · have hn : k none ≠ j none := by
          intro hn
          apply hj
          ext i
          cases i with
          | none => exact hn
          | some i => exact DFunLike.congr_fun hs i
        simp [hs, hn, hj]
      · simp [hs, hj]
  | add p q hp hq =>
    rw [map_add]
    change ((((optionEquivRight ℝ (Fin m)) p).coeff k.some +
      ((optionEquivRight ℝ (Fin m)) q).coeff k.some).coeff (k none)) = p.coeff k + q.coeff k
    rw [Polynomial.coeff_add,hp,hq]

/-- The uniform number of distinct roots for each nonzero polynomial of
    bounded total degree on the actual exponential curve. -/
theorem format_curve_polynomial_root_count (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    (p : MvPolynomial (Fin (m+1)) ℝ) (hp : p ≠ 0) {D : ℕ} (hD : p.totalDegree ≤ D)
    (l u : ℝ) :
    (Icc l u ∩ {t | MvPolynomial.eval (formatCurve a t) p = 0}).ncard ≤ (D+1)^(m+1)-1 := by
  classical
  let e := finSuccEquiv m
  let p' := renameEquiv ℝ e p
  let q := optionEquivRight ℝ (Fin m) p'
  have hp' : p' ≠ 0 := fun h => hp ((renameEquiv ℝ e).injective (h.trans (map_zero _).symm))
  have hq : q ≠ 0 := fun h => hp' ((optionEquivRight ℝ (Fin m)).injective (h.trans (map_zero _).symm))
  have hD' : p'.totalDegree ≤ D := (totalDegree_renameEquiv e p).le.trans hD
  have hc (k : q.support) : (k.val.optionElim (q.coeff k.val).natDegree) ∈ p'.support := by
    have hk : q.coeff k.val ≠ 0 := MvPolynomial.mem_support_iff.mp k.property
    rw [MvPolynomial.mem_support_iff, ← format_option_right_coeff]
    simpa only [Finsupp.some_optionElim, Finsupp.optionElim_apply_none, leadingCoeff, q] using
      leadingCoeff_ne_zero.mpr hk
  have hpart (k : q.support) (i : Option (Fin m)) :
      (k.val.optionElim (q.coeff k.val).natDegree) i ≤ D :=
    ((le_degreeOf_of_mem_support i (hc k)).trans (degreeOf_le_totalDegree _ _)).trans hD'
  let embed (k : q.support) (i : Fin m) : Fin (D+1) :=
    ⟨k.val i, Nat.lt_succ_of_le (by simpa only [Finsupp.optionElim_apply_some] using hpart k (some i))⟩
  have he : Function.Injective embed := by
    intro j k h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  have hcard := Fintype.card_le_of_injective embed he
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hcard
  have hweight : ∑ i ∈ q.support, ((q.coeff i).natDegree+1) ≤ (D+1)^(m+1) := calc
    _ ≤ ∑ _ ∈ q.support, (D+1) := Finset.sum_le_sum fun i hi => Nat.succ_le_succ (by
      simpa only [Finsupp.optionElim_apply_none] using hpart ⟨i,hi⟩ none)
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul, pow_succ]; exact Nat.mul_le_mul_right _ hcard
  have hR := format_exp_polynomial_root_count q.support (fun i => q.coeff i)
    (fun k => ∑ i, (k i:ℝ)*a i) (support_nonempty.mpr hq)
    (fun i hi => MvPolynomial.mem_support_iff.mp hi) (format_curve_exponent_injective a ha).injOn l u
  have hEval (t : ℝ) : MvPolynomial.eval (formatCurve a t) p =
      formatExpPoly q.support (fun i => q.coeff i) (fun k => ∑ i, (k i:ℝ)*a i) t := by
    have he₁ : (fun i : Option (Fin m) => i.elim t (fun j => Real.exp (a j*t))) ∘ e = formatCurve a t := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp [e, formatCurve]
    rw [← he₁, ← eval_rename]
    change eval _ p' = _
    exact format_curve_eval_expand p' a t
  simpa only [hEval] using hR.trans (Nat.sub_le_sub_right hweight 1)

end Curve

#print axioms Network.format_curve_polynomial_root_count

end Network
