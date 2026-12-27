import Network.FormatGridEntropy

namespace Network

open Set Finset MeasureTheory

/-- A finite encoding of the untruncated floor on the compact source
    interval. The cap only affects points outside the source interval. -/
noncomputable def formatFloorLabel (a x : ℝ) : Fin (⌈a⌉₊+1) :=
  ⟨min ⌈a⌉₊ ⌊a*x⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem formatFloorLabel_measurable (a : ℝ) : Measurable (formatFloorLabel a) := by
  let e (n : ℕ) : Fin (⌈a⌉₊+1) := ⟨min ⌈a⌉₊ n, Nat.lt_succ_of_le (min_le_left _ _)⟩
  exact (measurable_of_countable e).comp (measurable_const.mul measurable_id).nat_floor

theorem formatFloorLabel_value {a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (formatFloorLabel a x).val = ⌊a*x⌋₊ := by
  apply min_eq_right
  apply Nat.floor_le_of_le
  exact (mul_le_of_le_one_right ha hx.2).trans (Nat.le_ceil _)

private theorem formatFloorLabel_bounds {a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ((formatFloorLabel a x).val : ℝ) ≤ a*x ∧ a*x ≤ (formatFloorLabel a x).val+1 := by
  rw [formatFloorLabel_value ha hx]
  exact ⟨Nat.floor_le (mul_nonneg ha hx.1), (Nat.lt_floor_add_one _).le⟩

/-- A coarser interval label meets at most four labels at resolution at
    most twice as fine, allowing closed endpoints in both descriptions. -/
theorem format_entropy_compare_shifted_bins (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) {m n : ℕ}
    (P : ℝ → Fin m) (Q : ℝ → Fin n) (hP : Measurable P) (hQ : Measurable Q)
    {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ 2*b)
    (hp : ∀ x ∈ Icc (0 : ℝ) 1, ((P x).val : ℝ) ≤ a*x+c ∧ a*x+c ≤ (P x).val+1)
    (hq : ∀ x ∈ Icc (0 : ℝ) 1, ((Q x).val : ℝ) ≤ b*x+t ∧ b*x+t ≤ (Q x).val+1) :
    shannonBits (atomMass μ P) ≤ shannonBits (atomMass μ Q) + Real.logb 2 4 := by
  classical
  let J : Finset (Fin m × Fin n) := univ.filter fun p => ∃ x ∈ Set.Icc (0 : ℝ) 1, p = (P x,Q x)
  have hJ (x : ℝ) (hx : x ∈ Set.Icc 0 1) : (P x,Q x) ∈ J :=
    mem_filter.mpr ⟨mem_univ _, x, hx, rfl⟩
  refine format_entropy_compare_finite μ P Q measurableSet_Icc hμ hP hQ J hJ (M := 4) (by decide) ?_
  intro q
  let T := fiberFinset (fun j : J => j.val.2) q
  change T.card ≤ 4
  by_cases hT : T.Nonempty
  · obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image T (fun p => p.val.1.val) hT
    let A := Finset.Icc u.val.1.val (u.val.1.val+3)
    have hmaps : Set.MapsTo (fun p : J => p.val.1.val) (↑T : Set J) A := by
      intro v hv
      have hvu := hmin v hv
      obtain ⟨x,hx,hvx⟩ := (mem_filter.mp v.property).2
      obtain ⟨y,hy,huy⟩ := (mem_filter.mp u.property).2
      have hQeq : Q x = Q y := (congrArg Prod.snd hvx).symm.trans
        (((mem_fiberFinset _ _ _).mp hv).trans
         (((mem_fiberFinset _ _ _).mp hu).symm.trans (congrArg Prod.snd huy)))
      have hB : b*(x-y) ≤ 1 := by
        have h₁ := (hq x hx).2
        rw [hQeq] at h₁
        linarith only [h₁, (hq y hy).1]
      have hAB : a*(x-y) ≤ 2 := by
        have hxy : x-y ≤ 1/b := (le_div_iff₀ hb).mpr (by simpa only [mul_comm] using hB)
        calc
          _ ≤ a * (1/b) := mul_le_mul_of_nonneg_left hxy ha
          _ = a/b := by ring
          _ ≤ _ := (div_le_iff₀ hb).mpr hab
      have hle : ((P x).val : ℝ) ≤ (P y).val + 3 := by
        linarith only [(hp x hx).1, (hp y hy).2, hAB]
      have hle' : (P x).val ≤ (P y).val + 3 := by exact_mod_cast hle
      refine Finset.mem_Icc.mpr ⟨hvu, ?_⟩
      simpa only [congrArg (fun p : Fin m × Fin n => p.1.val) hvx,
        congrArg (fun p : Fin m × Fin n => p.1.val) huy] using hle'
    have hinj : Set.InjOn (fun p : J => p.val.1.val) (↑T : Set J) := by
      intro u hu v hv h
      apply Subtype.ext
      exact Prod.ext (Fin.ext h) (((mem_fiberFinset _ _ _).mp hu).trans ((mem_fiberFinset _ _ _).mp hv).symm)
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (by simp [A]; omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

theorem format_entropy_compare_bins (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) {m n : ℕ}
    (P : ℝ → Fin m) (Q : ℝ → Fin n) (hP : Measurable P) (hQ : Measurable Q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ 2*b)
    (hp : ∀ x ∈ Icc (0 : ℝ) 1, ((P x).val : ℝ) ≤ a*x ∧ a*x ≤ (P x).val+1)
    (hq : ∀ x ∈ Icc (0 : ℝ) 1, ((Q x).val : ℝ) ≤ b*x ∧ b*x ≤ (Q x).val+1) :
    shannonBits (atomMass μ P) ≤ shannonBits (atomMass μ Q) + Real.logb 2 4 :=
  format_entropy_compare_shifted_bins μ hμ P Q hP hQ ha hb hab
    (c := 0) (t := 0) (by simpa only [add_zero] using hp) (by simpa only [add_zero] using hq)

noncomputable def formatFloorEntropy (μ : Measure ℝ) (a : ℝ) : ℝ :=
  shannonBits (atomMass μ (formatFloorLabel a))

theorem formatFloorEntropy_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    0 ≤ formatFloorEntropy μ a := by
  unfold formatFloorEntropy shannonBits shannon
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  apply Finset.sum_nonneg
  intro i _
  exact Real.negMulLog_nonneg (atomMass_nonneg _ _ _) (by
    unfold atomMass
    exact measureReal_le_one)

theorem format_floor_dyadic_entropy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) (n : ℕ) {a : ℝ}
    (ha : (2 : ℝ)^n ≤ a) (hb : a ≤ 2*(2 : ℝ)^n) :
    formatFloorEntropy μ a ≤ formatPrefixEntropy μ 2 n + Real.logb 2 4 ∧
    formatPrefixEntropy μ 2 n ≤ formatFloorEntropy μ a + Real.logb 2 4 := by
  have hpow : 0 < (2 : ℝ)^n := by positivity
  have ha' : 0 < a := hpow.trans_le ha
  constructor
  · exact format_entropy_compare_bins μ hμ _ _ (formatFloorLabel_measurable a)
      (formatPrefix_measurable 2 n) ha'.le hpow hb
      (fun _ => formatFloorLabel_bounds ha'.le) (fun _ => prefixIndex_bounds (by decide) n)
  · exact format_entropy_compare_bins μ hμ _ _ (formatPrefix_measurable 2 n)
      (formatFloorLabel_measurable a) hpow.le ha' (by linarith)
      (fun _ => prefixIndex_bounds (by decide) n) (fun _ => formatFloorLabel_bounds ha'.le)

#print axioms Network.format_floor_dyadic_entropy

end Network
