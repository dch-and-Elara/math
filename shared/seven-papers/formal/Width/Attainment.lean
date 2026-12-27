import Width.LocalizationBox
import Width.WordRatio
import Width.Return

open Set Filter MeasureTheory
open scoped Matrix BigOperators Function Topology

namespace Width

variable {I Ω L : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
    [Countable L] [MeasurableSpace L] [MeasurableSingletonClass L]

theorem matrixWord_congr_prefix {R : Type*} [Semiring R] {A B : ℕ → Matrix I I R}
    (n : ℕ) (h : ∀ j < n, A j = B j) : matrixWord A n = matrixWord B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [matrixWord, matrixWord, h n (Nat.lt_succ_self _), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

omit [Fintype I] [DecidableEq I] in theorem zeros_closed (J : Ideal (MvPolynomial I ℝ)) : IsClosed (zeros J) := by
  rw [show zeros J = ⋂ p : J, {y | MvPolynomial.eval y p.val = 0} by ext; simp [zeros]]
  exact isClosed_iInter (fun p => isClosed_eq p.val.continuous_eval continuous_const)

theorem ae_comp_preserving (μ : Measure Ω) {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {P : Ω → Prop} (hPm : MeasurableSet {z | P z}) (hP : ∀ᵐ z ∂μ, P z) :
    ∀ᵐ z ∂μ, P (T z) := by
  apply (ae_map_iff hT.measurable.aemeasurable hPm).mp
  rwa [hT.map_eq]

/-- The stationary return argument downstream of the positive-column lemma.
    Recurrence inside D supplies as many disjoint improving blocks as needed. -/
theorem attainment_of_positive_column_return (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (lab : Ω → L) (hlab : Measurable lab)
    (B : L → Matrix I I ℝ) (hB : ∀ l i j, 0 ≤ B l i j)
    (x : Ω → I → ℝ) (hx : Measurable x) (G : ConeGauge I)
    (hlaw : ∀ᵐ z ∂μ, ∀ j : ℕ, x (T^[j] z) ∈ G.unit ∧
        B (lab (T^[j] z)) *ᵥ x (T^[j] z) = x (T^[j+1] z))
    (tests : Finset (MvPolynomial I ℝ))
    (hdesc : ∀ u ∈ G.unit, ∀ y,
      (∀ p ∈ tests, (MvPolynomial.eval y p = 0 ↔ MvPolynomial.eval u p = 0) ∧
        (0 < MvPolynomial.eval y p ↔ 0 < MvPolynomial.eval u p)) → y ∈ G.unit)
    (D : Set Ω) (hDm : MeasurableSet D) (hDμ : μ D ≠ 0)
    (support : Finset I) (col : I) (a : ℝ) (ha : 0 < a)
    (ell : ℕ) (Q : Matrix I I ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (hcol : ∀ i ∈ support, 0 < Q i col)
    (hstart : ∀ z ∈ D, (∀ i ∈ support, 0 < x z i) ∧ (∀ i ∉ support, x z i = 0) ∧ a ≤ x z col)
    (hend : ∀ z ∈ D, ∀ i ∉ support, x (T^[ell] z) i = 0)
    (hword : ∀ z ∈ D, matrixWord (fun j => B (lab (T^[j] z))) ell = Q) :
    ∃ (n : ℕ) (word : ℕ → L) (v : I → ℝ), 0 < n ∧ v ≠ 0 ∧
      matrixWord (B ∘ word) n *ᵥ v = v := by
  classical
  have hDunit : ∀ᵐ z ∂μ.restrict D, x z ∈ G.unit :=
    (ae_restrict_of_ae hlaw).mono (fun _ h => (h 0).1)
  obtain ⟨E,hED,hEm,hEμ,hstable,p,hpu,⟨z₀,hz₀,rfl⟩,hps,hpz,hpatch⟩ :=
    essential_localization μ x hx hDm hDμ G.unit hDunit tests hdesc
  let p := x z₀
  let J := essentialIdeal μ x E
  let Z := zeros J
  obtain ⟨e,he,he₁,hbox⟩ := outer_box_in_nhds hpu.1 hpatch
  have hlocal : Z ∩ coneBox p (3*e) ⊆ G.unit :=
    fun y h => hbox h.2 h.1
  have hpsz := hstart z₀ (hED hz₀)
  obtain ⟨W,hWE,hWm,hWμ,hWbox⟩ :=
    box_positive_event μ x hx E hEm support p hps hpsz.1 hpsz.2.1
      (fun z hz => (hstart z (hED hz)).2.1) (e/8) (by positivity)
  obtain ⟨M,_,_,hbnd⟩ := G.unit_bounds
  obtain ⟨c,hc,hc₁,hshare⟩ := positive_column_share Q hQ support col a (max M 1) ha
    (zero_lt_one.trans_le (le_max_right _ _)) hcol
  have hshrink : ∃ m : ℕ, (1-c)^m*(4*e) ≤ e/4 := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1-c by linarith)
      (show 1-c < 1 by linarith)).mul_const (4*e)
    have he' : 0 < e/4 := by positivity
    exact (ht.eventually_lt_const (by simpa using he')).exists.imp (fun _ hm => hm.le)
  obtain ⟨m,hm⟩ := hshrink
  have hfreq : ∀ᵐ z ∂μ.restrict W, ∃ᶠ j in atTop, T^[j] z ∈ D := by
    apply (ae_restrict_iff' hWm).2
    exact (hT.conservative.ae_mem_imp_frequently_image_mem hDm.nullMeasurableSet).mono
      (fun z h hz => h (hED (hWE hz)))
  obtain ⟨n,w,F,hn,hFW,hFm,hFμ,hF⟩ :=
    fixed_word_return μ T hT lab hlab W D hWm hDm hWμ hfreq ell m
  let : NeBot (ae (μ.restrict F)) := ae_neBot.mpr (fun h => hFμ (Measure.restrict_eq_zero.mp h))
  obtain ⟨z,hzF,hzlaw⟩ := ((ae_restrict_mem hFm).and (ae_restrict_of_ae hlaw)).exists
  let A : ℕ → Matrix I I ℝ := fun j => B (lab (T^[j] z))
  let y : ℕ → I → ℝ := fun j => x (T^[j] z)
  let P := matrixWord A n
  have hy (j : ℕ) : A j *ᵥ y j = y (j+1) := (hzlaw j).2
  have hyu (j : ℕ) : y j ∈ G.unit := (hzlaw j).1
  have hy₀ : y 0 ∈ coneBox p (e/8) := hWbox z (hFW hzF)
  have hyn : y n ∈ coneBox p (e/8) := hWbox _ (hF z hzF).1
  have hQj (j : ℕ) (hj : T^[j] z ∈ D) :
      matrixWord (fun k => A (j+k)) ell = Q := by
    rw [← hword (T^[j] z) hj]
    apply matrixWord_congr_prefix
    intro k _
    simp only [A, Function.iterate_add_apply, Nat.add_comm j k]
  have hJ (j : ℕ) (hj : T^[j] z ∈ D) : 0 < y j col ∧ ∀ i,
      c * y (j+ell) i ≤ matrixWord (fun k => A (j+k)) ell i col * y j col := by
    have hycol := (hstart _ hj).2.2
    have hState := matrixWord_state A y hy j ell
    rw [hQj j hj] at hState
    refine ⟨ha.trans_le hycol, fun i => ?_⟩
    rw [hQj j hj, ← hState]
    apply hshare (y j) hycol
    · intro r hr
      rw [hState]
      exact ((hbnd _ (hyu _)).1 r).2.trans (le_max_left _ _)
    · intro r hr
      rw [hState]
      simpa [y, Nat.add_comm j ell, Function.iterate_add_apply] using hend (T^[j] z) hj r hr
  have hFstable : essentialIdeal μ x F = J := hstable F (hFW.trans hWE) hFm hFμ
  have haE : ∀ᵐ z' ∂μ.restrict E, x z' ∈ Z := ae_mem_zeros_essential μ x E
  have haar : ∀ᵐ z' ∂μ.restrict F, x (T^[n] z') ∈ Z := by
    have haE' := (ae_restrict_iff' hEm).mp haE
    have hmP : MeasurableSet {z' | z' ∈ E → x z' ∈ Z} := by
      rw [show {z' | z' ∈ E → x z' ∈ Z} = Eᶜ ∪ x ⁻¹' zeros J by ext; simp [Z, imp_iff_not_or]]
      exact
      hEm.compl.union ((zeros_closed J).measurableSet.preimage hx)
    have hrep := ae_restrict_of_ae (s := F) (ae_comp_preserving μ (hT.iterate n) hmP haE')
    filter_upwards [hrep, ae_restrict_mem hFm] with z' h₁ hz'
    exact h₁ (hWE (hF z' hz').1)
  let Ppol : I → MvPolynomial I ℝ := fun i => ∑ j, MvPolynomial.C (P i j) * MvPolynomial.X j
  have hpol (u : I → ℝ) : (fun i => MvPolynomial.eval u (Ppol i)) = P *ᵥ u := by
    funext i
    simp [Ppol, Matrix.mulVec, dotProduct]
  have hmaps : Set.MapsTo (fun u => P *ᵥ u) Z Z := by
    intro u hu
    change P *ᵥ u ∈ Z
    rw [← hpol]
    apply polynomial_return_preserves_zeros μ x hFstable Ppol _ u hu
    filter_upwards [haar, ae_restrict_of_ae hlaw, ae_restrict_mem hFm] with z' h₁ h₂ hz'
    rw [hpol]
    have heq : P = matrixWord (fun j => B (lab (T^[j] z'))) n := by
      apply matrixWord_congr_prefix
      intro j hj
      exact congrArg B (((hF z hzF).2.1 ⟨j,hj⟩).trans ((hF z' hz').2.1 ⟨j,hj⟩).symm)
    rw [heq]
    have he' : matrixWord (fun j => B (lab (T^[j] z'))) n *ᵥ x z' = x (T^[n] z') := by
      simpa using matrixWord_state _ (fun j => x (T^[j] z')) (fun j => (h₂ j).2) 0 n
    rw [he']
    exact h₁
  let K := Z ∩ G.unit ∩ coneBox p e
  have hK : K.Nonempty := by
    refine ⟨p,⟨hpz,hpu⟩,?_⟩
    intro i
    constructor <;> nlinarith [mul_nonneg he.le (hpu.1 i)]
  have hPP : Set.MapsTo (fun u => P *ᵥ u) K K := by
    apply local_return_selfmap G Z P p (y n) e he he₁ hpu (hyu n) hyn hmaps hlocal
    intro u hu
    have hratio := ratio_of_nested_boxes he.le he₁ hpu.1 hu.2 hy₀
    obtain ⟨l,U,hl,hU,hw,h⟩ :=
      ratio_after_disjoint_returns A (fun j => hB _) y hy ell col c hc.le hc₁.le hJ
        u (1-2*e) (1+2*e) hratio m n (hF z hzF).2.2
    have heq : (1+2*e)-(1-2*e) = 4*e := by ring
    rw [heq] at hw
    exact ⟨l,U,hl,hU,hw.le.trans hm,h⟩
  obtain ⟨v,hv,hPv⟩ := fixed_vector_of_unit_selfmap G P K hK (fun _ h => h.1.2) hPP
  exact ⟨n,fun j => lab (T^[j] z),v,hn,hv,hPv⟩

end Width



