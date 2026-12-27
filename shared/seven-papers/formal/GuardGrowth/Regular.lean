import GuardGrowth.RegularModel

namespace Width.GuardGrowth

open Filter
open scoped Classical Topology Matrix.Norms.Operator BigOperators

variable {A H : Type*} {I : Type} [Fintype A] [Fintype H] [Fintype I]
    {r : A → A → Prop} {τ : ℝ}

/-- Perron--Frobenius, only on finite natural matrices, including reducible ones. -/
def FinitePF : Prop := ∀ (J : Type) [Fintype J] [DecidableEq J], PerronFrobenius J

private theorem common_lt {J : Type*} [Finite J] {f : J → ℝ}
    (hp : 0 < τ) (h : ∀ j, f j < τ) : ∃ b : ℝ, 0 < b ∧ b < τ ∧ ∀ j, f j < b := by
  let _ := Fintype.ofFinite J
  let F : Option J → ℝ := fun j => Option.elim j 0 f
  have hF (j : Option J) : F j < τ := by cases j with
    | none => exact hp
    | some j => exact h j
  let K := Finset.univ (α := Option J)
  have hK : K.Nonempty := ⟨none,Finset.mem_univ _⟩
  obtain ⟨j,_,he⟩ := Finset.exists_mem_eq_sup' hK F
  obtain ⟨b,hl,hu⟩ := exists_between (show K.sup' hK F < τ by rw [he]; exact hF j)
  exact ⟨b,(Finset.le_sup' F (show none ∈ K from Finset.mem_univ _)).trans_lt hl,
    hu,fun j => (Finset.le_sup' F (show some j ∈ K from Finset.mem_univ _)).trans_lt hl⟩

theorem root_limsup_le {c : ℕ → ℕ} {C b : ℝ} (hC : 0 < C) (hb : 0 < b)
    (hc : ∀ n, (c n : ℝ) ≤ C * b^n) : limsup (nthRoot c) atTop ≤ b := by
  have ht : Tendsto (fun n : ℕ => C ^ (n : ℝ)⁻¹ * b) atTop (𝓝 b) := by
    simpa using (((Real.continuous_const_rpow hC.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat).mul_const b
  have hle : ∀ᶠ n : ℕ in atTop, nthRoot c n ≤ C ^ (n : ℝ)⁻¹ * b := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) (hc n) (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.mul_rpow hC.le (pow_nonneg hb.le _),Real.pow_rpow_inv_natCast hb.le hn] at h
    exact h
  exact (limsup_le_limsup hle (isCoboundedUnder_le_of_le _ (x := (0 : ℝ))
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)) ht.isBoundedUnder_le).trans_eq ht.limsup_eq

theorem dfa_bound (PF : FinitePF) (Rep : AlphabetRepresentation (H := H) r τ)
    (hτ : 0 < τ) (hr : ∀ a, r a a) (hc : ConjugateAbove τ)
    (M : DFA A I) (hi : IndependentLanguage r (wordsOf M.accepts)) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ b < τ ∧
      ∀ n, (Fintype.card (LanguageWord n (wordsOf M.accepts)) : ℝ) ≤ C * b^n := by
  let P := fun q : EndState M => templateMatrix (Useful.moves M q)
  have hrad (q : EndState M) : radius (P q) < τ := by
    rw [show P q = templateMatrix (Useful.moves M q) by rfl,
      ← fixed_rate_eq_radius _ _ _ (Useful.connected M q) (Useful.code M q hi)]
    exact fixed_strict (PF _) Rep hτ hr hc _ _ _ (Useful.connected M q) (Useful.code M q hi)
  obtain ⟨b,hb,hbt,hall⟩ := common_lt hτ hrad
  have hbound (q : EndState M) := norm_pow_le_mul_pow_of_gelfandRadius_lt (complexMatrix (P q))
    (r := b) (hall q)
  choose C hC h using hbound
  have hsum : 0 ≤ ∑ q, C q := Finset.sum_nonneg (fun q _ => (hC q).le)
  refine ⟨(∑ q, C q)+1,b,by linarith,hb,hbt,fun n => ?_⟩
  rw [Useful.partition,Nat.cast_sum]
  apply le_trans (b := (∑ q, C q) * b^n)
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro q _
    rw [stationary_count _ _ _ n (Useful.code M q hi n)]
    exact (entry_le_norm_pow (P q) n _ _).trans (h q n)
  · exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hb.le _)

noncomputable def languageRate (L : Language A) :=
  limsup (nthRoot (fun n => Fintype.card (LanguageWord n (wordsOf L)))) atTop

theorem regular_strict (PF : FinitePF) (Rep : AlphabetRepresentation (H := H) r τ)
    (hτ : 0 < τ) (hr : ∀ a, r a a) (hc : ConjugateAbove τ)
    {L : Language A} (hreg : L.IsRegular) (hi : IndependentLanguage r (wordsOf L)) :
    languageRate L < τ := by
  obtain ⟨J,inst,M,rfl⟩ := hreg
  obtain ⟨C,b,hC,hb,hbt,h⟩ := dfa_bound PF Rep hτ hr hc M hi
  exact (root_limsup_le hC hb h).trans_lt hbt

theorem dfa_uniform (PF : FinitePF) (Rep : AlphabetRepresentation (H := H) r τ)
    (hτ : 0 < τ) (hr : ∀ a, r a a) (hc : ConjugateAbove τ) (I : Type) [Fintype I] :
    ∃ b : ℝ, b < τ ∧ ∀ M : DFA A I, IndependentLanguage r (wordsOf M.accepts) →
      languageRate M.accepts ≤ b := by
  have : Finite (DFA A I) := Finite.of_injective
    (fun M : DFA A I => (M.step,M.start,M.accept)) (by
      rintro ⟨f,x,F⟩ ⟨g,y,G⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rfl)
  let J := {M : DFA A I // IndependentLanguage r (wordsOf M.accepts)}
  have h (M : J) : languageRate M.val.accepts < τ :=
    regular_strict PF Rep hτ hr hc ⟨I,inferInstance,M.val,rfl⟩ M.property
  obtain ⟨b,_,hbt,hu⟩ := common_lt hτ h
  exact ⟨b,hbt,fun M hM => (hu ⟨M,hM⟩).le⟩

#print axioms dfa_bound
#print axioms regular_strict
#print axioms dfa_uniform

end Width.GuardGrowth
