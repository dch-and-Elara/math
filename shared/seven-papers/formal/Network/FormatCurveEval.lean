import Network.FormatCurvePolynomial
import Mathlib.Topology.Algebra.MvPolynomial

namespace Network

open Set Filter Finset MvPolynomial MeasureTheory
open scoped _root_.Topology

variable {m : ℕ}

/-- Splitting the parameter variable from the remaining curve variables turns
    every multivariable polynomial into an exponential polynomial. -/
theorem format_curve_eval_expand (p : MvPolynomial (Option (Fin m)) ℝ)
    (a : Fin m → ℝ) (t : ℝ) :
    let q := optionEquivRight ℝ (Fin m) p
    eval (fun i => i.elim t (fun j => Real.exp (a j*t))) p =
      ∑ k ∈ q.support, (q.coeff k).eval t * Real.exp ((∑ i, (k i : ℝ) * a i) * t) := by
  classical
  intro q
  let v (i : Fin m) := Real.exp (a i*t)
  let H := MvPolynomial.eval₂Hom (Polynomial.evalRingHom t) v
  have hhom : H.comp (optionEquivRight ℝ (Fin m)).toRingHom =
      MvPolynomial.eval (fun i : Option (Fin m) => i.elim t v) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [H]
    · intro i
      cases i with
      | none => simp [H]
      | some i => simp [H]
  have he : eval (fun i : Option (Fin m) => i.elim t v) p = q.eval₂ (Polynomial.evalRingHom t) v :=
    (DFunLike.congr_fun hhom p).symm
  rw [he, MvPolynomial.eval₂_eq']
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simp only [v, ← Real.exp_natCast_mul, ← Real.exp_sum, Finset.sum_mul, mul_assoc]

theorem format_curve_polynomial_nonzero (p : MvPolynomial (Option (Fin m)) ℝ) (hp : p ≠ 0)
    (a : Fin m → ℝ)
    (ha : Function.Injective (fun k : Fin m →₀ ℕ => ∑ i, (k i : ℝ) * a i)) :
    ∃ t : ℝ, eval (fun i => i.elim t (fun j => Real.exp (a j*t))) p ≠ 0 := by
  classical
  let q := optionEquivRight ℝ (Fin m) p
  have hq : q ≠ 0 := by
    intro h
    exact hp ((optionEquivRight ℝ (Fin m)).injective (h.trans (map_zero _).symm))
  have hne : q.support.Nonempty := support_nonempty.mpr hq
  obtain ⟨t, ht⟩ := format_exp_polynomial_nonzero q.support hne (fun k => q.coeff k)
    (fun k => ∑ i, (k i : ℝ) * a i) (fun k hk => mem_support_iff.mp hk) ha.injOn
  exact ⟨t, by rwa [format_curve_eval_expand]⟩

/-- Distinct nonnegative integer exponent vectors have distinct exponent
    sums when the exponential rates are rationally linearly independent. -/
theorem format_curve_exponent_injective (a : Fin m → ℝ) (ha : LinearIndependent ℚ a) :
    Function.Injective (fun k : Fin m →₀ ℕ => ∑ i, (k i : ℝ) * a i) := by
  intro k l h
  have he : ∑ i : Fin m, ((k i : ℚ) - (l i : ℚ)) • a i = 0 := by
    simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have hw := (linearIndependent_iff'.mp ha) Finset.univ
    (fun i : Fin m => (k i : ℚ) - (l i : ℚ)) he
  ext i
  have hi := hw i (Finset.mem_univ _)
  exact_mod_cast sub_eq_zero.mp hi

/-- For the actual curve coordinates the pullback of every nonzero
    polynomial is a nonzero real analytic function. -/
theorem format_curve_pullback (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    (p : MvPolynomial (Fin (m+1)) ℝ) (hp : p ≠ 0) :
    (∀ t, AnalyticAt ℝ (fun x => eval (formatCurve a x) p) t) ∧
      ∃ t, eval (formatCurve a t) p ≠ 0 := by
  constructor
  · intro t
    have he (i : Fin (m+1)) : AnalyticAt ℝ (fun x => formatCurve a x i) t := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact analyticAt_id
      · exact analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)
    exact AnalyticAt.aeval_mvPolynomial he p
  · let e := finSuccEquiv m
    let q := renameEquiv ℝ e p
    have hq : q ≠ 0 := fun h => hp ((renameEquiv ℝ e).injective (h.trans (map_zero _).symm))
    obtain ⟨t, ht⟩ := format_curve_polynomial_nonzero q hq a (format_curve_exponent_injective a ha)
    refine ⟨t, ?_⟩
    have he : (fun i : Option (Fin m) => i.elim t (fun j => Real.exp (a j*t))) ∘ e =
        formatCurve a t := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp [e, formatCurve]
    change eval _ (rename e p) ≠ 0 at ht
    rwa [eval_rename, he] at ht

theorem format_curve_pushforward_zero (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    (p : MvPolynomial (Fin (m+1)) ℝ) (hp : p ≠ 0)
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.NullSingletonClass μ]
    {K : Set ℝ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    (μ.map (formatCurve a)) {x | eval x p = 0} = 0 := by
  have hm : Continuous (formatCurve a) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_id
    · exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hm' : MeasurableSet {x : Block (m+1) | eval x p = 0} :=
    isClosed_eq (p.continuous_eval) continuous_const |>.measurableSet
  rw [MeasureTheory.Measure.map_apply hm.measurable hm']
  obtain ⟨han, hne⟩ := format_curve_pullback a ha p hp
  have hz := format_analytic_zero_mass μ han hne hK
  have hs : (formatCurve a) ⁻¹' {x | eval x p = 0} ⊆
      (K ∩ {t | eval (formatCurve a t) p = 0}) ∪ Kᶜ := by
    intro x hx
    by_cases hh : x ∈ K
    · exact Or.inl ⟨hh,hx⟩
    · exact Or.inr hh
  exact MeasureTheory.measure_mono_null hs (MeasureTheory.measure_union_null hz hμ)

#print axioms Network.format_curve_pushforward_zero
#print axioms Network.format_curve_eval_expand
#print axioms Network.format_curve_polynomial_nonzero
#print axioms Network.format_curve_exponent_injective

end Network
